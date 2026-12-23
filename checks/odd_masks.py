"""Enumerate legal odd-subcube masks and classify them by cube symmetry.
This test does not check extension trees or prove the eleven-point theorem.
"""
from itertools import combinations, permutations, product
from math import gcd, comb
from collections import Counter, defaultdict
if not __debug__:
    raise RuntimeError("Run without -O")
GRID = list(product(range(7), repeat=3))
B = [i for i, (x, y, z) in enumerate(GRID) if x & y & z & 1]
SMALL = list(product(range(3), repeat=3))


def cross(x, y):
    a, b, c = x
    d, e, f = y
    return b*f - c*e, c*d - a*f, a*e - b*d


def enumerate_masks():
    # Group pairs by primitive direction and moment. Lexicographic order fixes the sign.
    buckets = defaultdict(set)
    for i, j in combinations(range(343), 2):
        delta = tuple(b - a for a, b in zip(GRID[i], GRID[j]))
        step = tuple(d // gcd(*delta) for d in delta)
        buckets[step, cross(step, GRID[i])].update((i, j))
    lines = [v for v in buckets.values() if len(v) >= 3]
    small = [sorted(set(B) & v) for v in lines if len(set(B) & v) == 3]
    print("Lines, triples, odd lines:", len(lines), sum(comb(len(v), 3) for v in lines), len(small))
    assert (len(lines), sum(comb(len(v), 3) for v in lines), len(small)) == (4429, 16427, 49)
    inside = [sum(1 << B.index(x) for x in v) for v in small if v[-1] in B[:9]]
    bridges = [(1 << B.index(x), 1 << (B.index(y)-9), 1 << (B.index(z)-18))
               for x, y, z in small if x in B[:9] and z in B[18:]]
    assert len(inside) == 8 and len(bridges) == 25
    legal = [a for a in range(512) if all(a & c != c for c in inside)]
    cap = max(a.bit_count() for a in legal)
    masks = set()
    # Fix layers zero and one. The through-lines then constrain the last layer.
    for a, b in product(legal, repeat=2):
        need = 12 - a.bit_count() - b.bit_count()
        if need > cap:
            continue
        forbidden = 0
        for x, y, z in bridges:
            if a & x and b & y:
                forbidden |= z
        masks.update(a | (b << 9) | (c << 18) for c in legal
                     if c.bit_count() >= need and not c & forbidden)
    return masks


def members(m):
    return [i for i in range(27) if (m >> i) & 1]


def actions():
    return [[1 << SMALL.index(tuple(1 + t * (x[p]-1) for p, t in zip(perm, signs)))
             for x in SMALL]
            for perm in permutations(range(3)) for signs in product((-1, 1), repeat=3)]



def main():
    masks=enumerate_masks()
    counts=Counter(m.bit_count() for m in masks)
    assert len(masks)==190165 and counts[12]==155017 and max(counts)==16
    symmetries=actions()
    classes=Counter()
    while masks:
        m=next(iter(masks))
        occupied=members(m)
        orbit={sum(g[j] for j in occupied) for g in symmetries}
        assert orbit <= masks and m in orbit
        classes[m.bit_count()]+=1
        masks.difference_update(orbit)
    assert sum(classes.values())==4320 and classes[12]==3464
    print("Odd sites | Legal masks | Orbits")
    for k in sorted(counts):
        print(f"{k:9} | {counts[k]:11} | {classes[k]:6}")
    print("Verified 190,165 masks in 4,320 orbits. Excludes no extensions by itself.")

if __name__=="__main__":
    main()
