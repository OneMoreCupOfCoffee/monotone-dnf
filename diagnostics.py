"""Small diagnostics for the paper. Run python -B diagnostics.py, no network."""
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb, log, isqrt


# Adaptive tree for a non-symmetric test case; 0-based probe labels.
n = 5
masks = (3, 6, 12, 24)
def f(x):
    return any(x & m == m for m in masks)


@cache
def solve(seen=0, ones=0):
    if f(ones) or not f(ones | (31 ^ seen)):
        return (F(0), -1)
    candidates = []
    for i in range(n):
        b = 1 << i
        if not seen & b:
            ll = solve(seen | b, ones)[0]
            rr = solve(seen | b, ones | b)[0]
            candidates.append((1 + (ll + rr)/2, i))
    return min(candidates)


def path(x):
    s = a = 0
    steps = []
    while True:
        i = solve(s, a)[1]
        if i == -1:
            return tuple(steps)
        steps.append((i, (x >> i) & 1))
        s |= 1 << i
        a = s & x


def transition(x, y, cut, shift):
    """Build the coupling from full inputs, including unqueried bits."""
    keep = sum(1 << i for i, _ in path(x)[:cut])
    if (x ^ y) & keep:
        return F(0)
    w = F(1)
    for i in range(n):
        if keep >> i & 1:
            continue
        a, b = (x >> i) & 1, (y >> i) & 1
        if a == (shift > 0):
            if a != b:
                return F(0)
        else:
            w *= 2*abs(shift) if a != b else 1 - 2*abs(shift)
    return w


def tilts():
    xs = range(32)
    paths = {x: path(x) for x in xs}
    assert solve()[0] == F(45,16)
    checked = 0
    for cut, shift in product(range(n+1), [F(j, 16) for j in (-4,-3,-2,-1,1,2,3,4)]):
        h = abs(shift)
        mass = {}
        changed = F(0)
        for x in xs:
            row = [transition(x,y,cut,shift) for y in xs]
            assert sum(row) == 1
            for y, v in enumerate(row):
                if v:
                    assert paths[x][:cut] == paths[y][:cut]
                    assert (x & y) == (x if shift > 0 else y)
                    changed += v * (f(x) != f(y))/32
                    q = paths[y]
                    mass[q] = mass.get(q,F(0)) + v/32
        fair = {t: F(1,2**len(t)) for t in set(paths.values())}
        assert sum(mass.values()) == sum(fair.values()) == 1
        for t, prob in mass.items():
            p = F(1,2**min(cut,len(t)))
            for _, value in t[cut:]:
                p *= F(1,2) + shift * (2*value - 1)
            assert prob == p
        tv = sum(abs(mass[t]-p) for t,p in fair.items())/2
        kl = sum(float(p)*log(p/mass[t]) for t,p in fair.items())
        tail = sum(max(0,len(t)-cut)*p for t,p in fair.items())
        assert abs(kl + float(tail)*log(1-4*h*h)/2) < 1e-12
        assert changed <= tv and 2*tv*tv <= kl + 1e-12
        checked += 1
    print(f"Two-sided tilt: {checked} cuts/biases on the five-bit path. Coupling, transcript laws,"
          " KL, total variation and Pinsker bound pass.")


def bands():
    print("Sections 4 and 5: exact selector ratios and band means. D is log2(payload count).")
    print("       D  type     k     a    fair band mass    min mean    max mean")
    for d in [64, 256, 1024, 4096]:
        nbits = 1 << d
        for mode in ["sparse", "dense"]:
            k = d.bit_length()-1 if mode == "sparse" else isqrt(d)
            labels = nbits//k if mode == "sparse" else nbits << k
            a = 0
            num, den = labels, 1
            while num * (4*d - a) >= den * (8*d - a):
                num *= 4*d - a
                den *= 8*d - a
                a += 1
            mu = F(num,den)
            assert d <= 2*a and 10*a <= 11*d and 1 <= mu <= 4
            mass = 0
            values = []
            counts = comb(8*d,4*d)
            for j in range(1, k+1):
                ratio = F(4*d+j,4*d+j-a)
                assert F(11,10) <= ratio <= F(14,10)
                mu *= ratio
                counts = counts*(4*d-j+1)//(4*d+j)
                if j*2 >= k:
                    mass += counts
                    values.append(mu)
            assert min(values)**2 >= F(11,10)**k and max(values) <= 4*F(14,10)**k
            print(f"  {d:6d}  {mode:6s} {k:3d} {a:5d} {mass/(1<<(8*d)):17.6g} "
                  f"{float(min(values)):11.5g} {float(max(values)):11.5g}")
    print("These parameter checks are not measured gains. Several asymptotic estimates are loose even here.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Checks require Python assertions")
    tilts()
    bands()
    assert F(7,5)**2 < 2 and F(11,10)**16 > 2
    print("Both exponential comparisons in the lower bounds pass.")
