#!/usr/bin/env python3
"""sntrup761-py: Streamlined NTRU Prime 761 in pure Python.

sntrup761 is the lattice KEM inside OpenSSH's default key exchange from 9.0 to 9.9,
`sntrup761x25519-sha512`. This file follows the NTRU Prime round-3 specification and
produces the same bytes as the C code OpenSSH ships (sntrup761.c).

    pk, sk = keygen()                 # 1158 and 1763 bytes
    key, ct = encaps(pk)              # 32 and 1039 bytes
    assert decaps(ct, sk) == key

Standard library only. Educational: not constant-time. Do not protect real data with it.
"""
import hashlib
import os
import struct
import sys

P, Q, W = 761, 4591, 286              # x^P - x - 1, coefficients mod Q, weight W
Q12 = (Q - 1) // 2
SMALL_BYTES = (P + 3) // 4            # 191: a small polynomial, 2 bits per coefficient
ROUNDED_BYTES = 1007
PUBLICKEY_BYTES = 1158
SECRETKEY_BYTES = 2 * SMALL_BYTES + PUBLICKEY_BYTES + SMALL_BYTES + 32   # f, 1/g, pk, rho, Hash4(pk)
CIPHERTEXT_BYTES = ROUNDED_BYTES + 32
SHARED_BYTES = 32

_LIMBS = struct.Struct(f"<{P}Q")
_PRODUCT = struct.Struct(f"<{2 * P}Q")


# ---- arithmetic in Z_m[x] / (x^P - x - 1) -----------------------------------

def _mul(a, b, m):
    """Product of two polynomials (lists of P ints, any sign) with coefficients in [0, m).

    Both are packed into one big integer each, 64 bits per coefficient, so a single
    integer multiplication does the whole schoolbook product. 761 * 4590^2 < 2^64,
    so no coefficient spills into its neighbour.
    """
    x = int.from_bytes(_LIMBS.pack(*[c % m for c in a]), "little")
    y = int.from_bytes(_LIMBS.pack(*[c % m for c in b]), "little")
    c = list(_PRODUCT.unpack((x * y).to_bytes(16 * P, "little")))
    for i in range(2 * P - 2, P - 1, -1):       # x^P = x + 1
        c[i - P] += c[i]
        c[i - P + 1] += c[i]
    return [v % m for v in c[:P]]


def _inverse(a, m):
    """Inverse of a in F_m[x] / (x^P - x - 1), m prime, or None if a has no inverse.

    Extended Euclid on (x^P - x - 1, a). The reference uses a constant-time divstep
    loop; the answer is the same because the inverse is unique.
    """
    r0 = [m - 1, m - 1] + [0] * (P - 2) + [1]
    r1 = [c % m for c in a]
    while r1 and r1[-1] == 0:
        r1.pop()
    t0, t1 = [], [1]
    while r1:
        n, lead = len(r1), pow(r1[-1], -1, m)
        shift = len(r0) - n
        quotient, r = [], r0
        for k in range(shift, -1, -1):          # long division of r0 by r1
            c = r[k + n - 1] * lead % m
            quotient.append((k, c))
            if c:
                r[k:k + n] = [(u - c * v) % m for u, v in zip(r[k:k + n], r1)]
        del r[n - 1:]
        while r and r[-1] == 0:
            r.pop()
        t = t0 + [0] * (shift + len(t1) - len(t0))
        nt = len(t1)
        for k, c in quotient:                   # t = t0 - quotient * t1
            if c:
                t[k:k + nt] = [(u - c * v) % m for u, v in zip(t[k:k + nt], t1)]
        r0, r1, t0, t1 = r1, r, t1, t
    if len(r0) != 1:
        return None                             # a shares a factor with the modulus
    scale = pow(r0[0], -1, m)
    out = [c * scale % m for c in t0[:P]]
    return out + [0] * (P - len(out))


def _center3(v):
    return [(c + 1) % 3 - 1 for c in v]


def _center_q(v):
    return [(c + Q12) % Q - Q12 for c in v]


# ---- byte encodings (NTRU Prime specification, section "Encoding") -----------

def _encode(R, M):
    """Pack integers 0 <= R[i] < M[i] < 16384 into bytes, merging neighbours pairwise."""
    out = bytearray()
    while len(R) > 1:
        R2, M2 = [], []
        for i in range(0, len(R) - 1, 2):
            r, m = R[i] + R[i + 1] * M[i], M[i] * M[i + 1]
            while m >= 16384:
                out.append(r & 255)
                r >>= 8
                m = (m + 255) >> 8
            R2.append(r)
            M2.append(m)
        if len(R) & 1:
            R2.append(R[-1])
            M2.append(M[-1])
        R, M = R2, M2
    r, m = R[0], M[0]
    while m > 1:
        out.append(r & 255)
        r >>= 8
        m = (m + 255) >> 8
    return bytes(out)


def _decode(S, M, pos=0):
    """Inverse of _encode. Out-of-range input is reduced, never rejected, as in the reference."""
    n = len(M)
    if n == 1:
        if M[0] == 1:
            return [0]
        if M[0] <= 256:
            return [S[pos] % M[0]]
        return [(S[pos] + (S[pos + 1] << 8)) % M[0]]
    M2, bottom = [], []
    for i in range(0, n - 1, 2):
        m = M[i] * M[i + 1]
        if m > 256 * 16383:
            bottom.append((65536, S[pos] + 256 * S[pos + 1]))
            pos += 2
            M2.append((((m + 255) >> 8) + 255) >> 8)
        elif m >= 16384:
            bottom.append((256, S[pos]))
            pos += 1
            M2.append((m + 255) >> 8)
        else:
            bottom.append((1, 0))
            M2.append(m)
    if n & 1:
        M2.append(M[-1])
    R2 = _decode(S, M2, pos)
    out = []
    for i in range(0, n - 1, 2):
        t, r = bottom[i // 2]
        r1, r0 = divmod(r + t * R2[i // 2], M[i])
        out += [r0, r1 % M[i + 1]]
    if n & 1:
        out.append(R2[-1])
    return out


_MQ = [Q] * P
_MR = [(Q + 2) // 3] * P


def _rq_encode(h):
    return _encode([c + Q12 for c in h], _MQ)


def _rq_decode(s):
    return [c - Q12 for c in _decode(s, _MQ)]


def _rounded_encode(c):
    return _encode([(v + Q12) // 3 for v in c], _MR)


def _rounded_decode(s):
    return [3 * v - Q12 for v in _decode(s, _MR)]


def _small_encode(f):
    out = bytearray(SMALL_BYTES)
    for i in range(P // 4):
        a, b, c, d = f[4 * i:4 * i + 4]
        out[i] = ((a + 1) + ((b + 1) << 2) + ((c + 1) << 4) + ((d + 1) << 6)) & 255
    out[-1] = (f[-1] + 1) & 255
    return bytes(out)


def _small_decode(s):
    f = []
    for x in s[:P // 4]:
        f += [(x & 3) - 1, ((x >> 2) & 3) - 1, ((x >> 4) & 3) - 1, ((x >> 6) & 3) - 1]
    f.append((s[P // 4] & 3) - 1)
    return f


# ---- randomness, hashing ------------------------------------------------------

def _words(raw):
    if len(raw) != 4 * P:
        raise ValueError("the random source returned the wrong number of bytes")
    return struct.unpack(f"<{P}I", raw)


def _small_random(raw):
    """A uniform polynomial with coefficients in {-1, 0, 1} from 4P random bytes."""
    return [(((x & 0x3FFFFFFF) * 3) >> 30) - 1 for x in _words(raw)]


def _short_random(raw):
    """A polynomial with exactly W nonzero coefficients, by sorting tagged random words."""
    L = _words(raw)
    L = sorted([x & 0xFFFFFFFE for x in L[:W]] + [(x & 0xFFFFFFFC) | 1 for x in L[W:]])
    return [(x & 3) - 1 for x in L]


def _hash(prefix, data):
    return hashlib.sha512(bytes([prefix]) + data).digest()[:32]


# ---- the KEM ------------------------------------------------------------------

def keygen(randombytes=os.urandom):
    """Return (public_key, secret_key). `randombytes(n)` must return n random bytes."""
    while True:
        g = _small_random(randombytes(4 * P))
        ginv = _inverse(g, 3)                   # g must be invertible mod 3; retry if not
        if ginv is not None:
            break
    f = _short_random(randombytes(4 * P))
    h = _center_q(_mul(_inverse([3 * c for c in f], Q), g, Q))      # h = g / (3f)
    pk = _rq_encode(h)
    rho = randombytes(SMALL_BYTES)
    if len(rho) != SMALL_BYTES:
        raise ValueError("the random source returned the wrong number of bytes")
    return pk, _small_encode(f) + _small_encode(_center3(ginv)) + pk + rho + _hash(4, pk)


def _hide(r, pk, cache):
    """Encrypt the short polynomial r to pk and append the confirmation hash."""
    r_enc = _small_encode(r)
    hr = _center_q(_mul(_rq_decode(pk), r, Q))
    rounded = [c - ((c + 1) % 3 - 1) for c in hr]           # nearest multiple of 3
    return _rounded_encode(rounded) + _hash(2, _hash(3, r_enc) + cache), r_enc


def encaps(pk, randombytes=os.urandom):
    """Return (shared_key, ciphertext) for the holder of pk."""
    pk = bytes(pk)
    if len(pk) != PUBLICKEY_BYTES:
        raise ValueError(f"public key must be {PUBLICKEY_BYTES} bytes")
    r = _short_random(randombytes(4 * P))
    ct, r_enc = _hide(r, pk, _hash(4, pk))
    return _hash(1, _hash(3, r_enc) + ct), ct


def decaps(ct, sk):
    """Return the 32-byte shared key. A bad ciphertext gives a key derived from the
    secret value rho instead of an error (implicit rejection)."""
    ct, sk = bytes(ct), bytes(sk)
    if len(ct) != CIPHERTEXT_BYTES:
        raise ValueError(f"ciphertext must be {CIPHERTEXT_BYTES} bytes")
    if len(sk) != SECRETKEY_BYTES:
        raise ValueError(f"secret key must be {SECRETKEY_BYTES} bytes")
    f = _small_decode(sk[:SMALL_BYTES])
    ginv = _small_decode(sk[SMALL_BYTES:2 * SMALL_BYTES])
    pk = sk[2 * SMALL_BYTES:2 * SMALL_BYTES + PUBLICKEY_BYTES]
    rho = sk[-32 - SMALL_BYTES:-32]
    cache = sk[-32:]
    cf3 = _center_q([3 * c for c in _mul(_rounded_decode(ct), f, Q)])
    ev = _center3(_mul(_center3(cf3), ginv, 3))
    if sum(c & 1 for c in ev) == W:
        r = ev
    else:                                       # not a valid plaintext: use a fixed one
        r = [1] * W + [0] * (P - W)
    again, r_enc = _hide(r, pk, cache)
    if again == ct:
        return _hash(1, _hash(3, r_enc) + ct)
    return _hash(0, _hash(3, rho) + ct)


def main():
    pk, sk = keygen()
    key, ct = encaps(pk)
    ok = decaps(ct, sk) == key
    print(f"sntrup761: public key {len(pk)} B, secret key {len(sk)} B, ciphertext {len(ct)} B, "
          f"shared key {key.hex()[:16]}..., match={ok}")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
