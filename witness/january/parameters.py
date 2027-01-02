"""Exact coefficients and small initial rows for the January input files."""
from fractions import Fraction
from math import ceil
from pathlib import Path
import hashlib
import struct

S = 1 << 30
law = Path(__file__).with_name("law.txt").read_bytes()
if hashlib.sha256(law).hexdigest() != "b7ed6a6b257ba78402cf926d51c20b4d3d30a928c6e2da12739cb8bb6a80bdd8":
    raise ValueError("unexpected mask law")
W, H = [list(map(int, row.split())) for row in law.splitlines()]


def masses(x):
    w = W[x % 243]
    a = W[2*x % 243] - H[2*x % 81]
    b = w - a
    if b != (3*H[((2*x-1)//3) % 81] if x % 9 in (2, 8) else 0):
        raise ValueError("inconsistent marked mass")
    return w, a, b


def share(x):
    w, _, b = masses(x)
    return (2*S*b+w)//(2*w) if w else 0


def bias(x):
    return 1 - 2*Fraction(H[x % 81], W[x % 243])


def moves(x):
    """Sign, child, forward likelihood and reverse probability."""
    w, a, b = masses(x)
    y = 2*x
    yield 1, y, Fraction(a, W[y % 243]), Fraction(a, w)
    if b:
        z = (2*x-1)//3
        yield -1, z, Fraction(H[z % 81], W[z % 243]), Fraction(b, w)


def moments(x):
    left = right = cross = diag2 = side2 = 0
    for v, y, _, a in moves(x):
        e = v*bias(y)
        for u, z, p, b in moves(y):
            other = (3*z+1+243)//2 if u == 1 else (z+243*(z % 2))//2
            d = (1-p)*e
            r = (1-p)*bias(other)
            left += a*b*p*e
            right += a*b*r
            cross += a*b*d*r
            diag2 += a*b*d*d
            side2 += a*b*r*r
    return left, right, cross, diag2, side2


def seed(group, k, sign, x):
    if x % 3 == 0:
        return 0
    s = 2*sign-1
    if group == "Tide17":
        m = sum(a*(v*bias(y))**k for v, y, _, a in moves(x))
        return ceil(S*(1+s*m)/2)
    l, r, cross, d2, r2 = moments(x)
    if group == "Twin":
        return ceil(S*(1+(2*k-1)*l+s*r)/2)
    if group == "TwinQuad":
        return ceil(S*(2+(r2 if k else d2)+s*cross)/4)
    raise ValueError(group)


def tape_input(group, k, signs, n, dates):
    values = [len(signs), n, dates]
    values.extend(share(x) for x in range(243))
    for s in signs:
        values.extend(seed(group, k, s, x) for x in range(2187))
    return struct.pack(f"<{len(values)}I", *values)


def vector(k, sign):
    """Ten steps on 3^10 residues, then three periods packed in five-byte lanes."""
    n = 3**10
    p = [share(x) for x in range(243)]
    f = [seed("Tide17", k, sign, x) for x in range(729)] * (n//729)
    for _ in range(10):
        g = f[::2] + f[1::2]
        third = n//3
        for r in (2, 8):
            for i in range(r, n, 9):
                j = ((2*i-1)//3) % third
                top = max(f[j], f[j+third], f[j+2*third])
                a = p[i % 243]
                g[i] = ((S-a)*g[i]+a*top+4*S-1) >> 30
        f = g
    rows = [r for r in range(243) if r % 3] + [0]
    offs = [243*((pow(365, 10, 729)*h) % 243) for h in range(729)]
    return b"".join(f[i+j].to_bytes(5, "little") for i in rows for j in offs)


def upper_root(num, den):
    """Ceiling of 10^12 times the twelfth root of num/den."""
    if not den:
        return 0
    lo, hi = 0, 10**12
    while lo < hi:
        mid = (lo+hi)//2
        if mid**12*den >= num*10**144:
            hi = mid
        else:
            lo = mid+1
    return lo


RANK = {"power": (329, 320), "plus": (251, 250),
        "minus": (250, 251), "mirror": (320, 329)}
HEAVY = {91, 76, 175, 202, 121, 182, 152, 107, 161, 242}


def plane_input(name):
    def up(num, den):
        return (num+den-1)//den

    mode = {"tide": 0, "scale": 1}.get(name, 2)
    words = bytearray(struct.pack("<I", mode))
    d = 300_000_000 if mode == 1 else 10**9
    for i in range(729):
        if not i % 3:
            continue
        w, a, b = masses(i)
        y, z = 2*i % 243, ((2*i-1)//3) % 243
        if mode == 0:
            u = upper_root(W[y]-H[y % 81], W[y])
            v = upper_root(H[z % 81], W[z])
            coeff = (0, up(a*u, 1000*w), up(b*v, 1000*w))
        elif mode == 1:
            coeff = (up(5900*d*d*b, 10000*w), up(8409*d*a, 10000*w),
                     up((10140 if z in HEAVY else 10000)*d*b, 10000*w))
        else:
            p, q = RANK[name]
            coeff = (0, up(d*a, w), up(d*p*b, q*w))
        words += struct.pack("<QII", *coeff)
    return words
