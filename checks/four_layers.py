"""Verify all extensions of the two supplied four-layer patterns.

Python 3.10+, standard library only. Read literal data from the Lean sources.
The initial reduction to these two patterns is a separate proof obligation.
"""
from itertools import combinations, product
from math import comb
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent.parent
EARLY = ROOT / "lean" / "Upper81" / "early"
MIDDLE = ROOT / "lean" / "Upper81" / "middle"
I = range(7)
CUBE = frozenset(product(I, repeat=3))
# Layers in increasing order, expected number of free cells, claimed optimum.
CASES = (
    ((0, 1, 2, 3), 14, 62),
    ((1, 2, 3, 4), 9, 58),
    ((2, 3, 4, 5), 9, 58),
    ((3, 4, 5, 6), 14, 62),
    ((0, 2, 4, 6), 10, 58),
)


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def read_list(path, name, kind, pattern):
    """Read one literal list, rejecting unrecognized or incomplete entries."""
    declaration = rf"\bdef\s+{name}\s*:\s*List\s+{kind}\s*:=\s*\[([^\]]*)\]"
    found = re.findall(declaration, path.read_text(encoding="utf-8-sig"))
    require(len(found) == 1, f"{path}: expected one definition of {name}")
    item = rf"\s*{pattern}\s*"
    require(re.fullmatch(rf"{item}(?:,{item})*", found[0]),
            f"{path}: unexpected syntax in {name}")
    return tuple(tuple(map(int, entry)) for entry in re.findall(pattern, found[0]))


def collinear(p, q, r):
    """All three integer minors vanish exactly on a real line."""
    a, b, c = q[0] - p[0], q[1] - p[1], q[2] - p[2]
    d, e, f = r[0] - p[0], r[1] - p[1], r[2] - p[2]
    return a * e == b * d and a * f == c * d and b * f == c * e


def check_points(points, size, label):
    require(len(points) == size, f"{label}: expected {size} points, got {len(points)}")
    seen = set()
    for p in points:
        require(p in CUBE, f"{label}: out-of-bounds point {p}")
        require(p not in seen, f"{label}: duplicate point {p}")
        seen.add(p)
    for p, q, r in combinations(points, 3):
        if collinear(p, q, r):
            raise ValueError(f"{label}: collinear triple {p}, {q}, {r}")


def witness(path, name, size, layers=()):
    points = read_list(path, name, "Point", r"⟨\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*⟩")
    check_points(points, size, name)
    for x in layers:
        count = sum(p[0] == x for p in points)
        require(count >= 13, f"{name}: layer {x} has only {count} points")
    print(f"{name}: {size} distinct grid points, {comb(size, 3):,} triples checked.")


def shape_list(path):
    pattern = r"\(\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*\)"
    shapes = read_list(path, "choices", "Shape", pattern)
    require(len(shapes) == len(set(shapes)) == 2, f"{path}: expected two different patterns")
    for j, masks in enumerate(shapes):
        for i, mask in enumerate(masks):
            require(0 <= mask < 1 << 49 and mask.bit_count() == 13,
                    f"{path}: pattern {j}, layer {i} is not a 13-point mask")
    return shapes


def exact_extension(masks, layers, expected_free, label):
    base = tuple((x, y, z) for x, mask in zip(layers, masks, strict=True)
                 for y in I for z in I if mask & (1 << (7 * y + z)))
    check_points(base, 52, label)
    # Include the four represented layers as well. A point is ineligible
    # precisely when it forms a triple with two of the 52 fixed points.
    free = tuple(p for p in sorted(CUBE.difference(base))
                 if not any(collinear(p, q, r) for q, r in combinations(base, 2)))
    n = len(free)
    require(n == expected_free, f"{label}: expected {expected_free} free cells, found {n}")

    # Every remaining illegal triple has two or three free members. Encode
    # these forbidden subsets as bit masks, then try all 2**n subsets.
    forbidden = []
    for i, j in combinations(range(n), 2):
        if any(collinear(free[i], free[j], p) for p in base):
            forbidden.append((1 << i) | (1 << j))
    for i, j, k in combinations(range(n), 3):
        if collinear(free[i], free[j], free[k]):
            forbidden.append((1 << i) | (1 << j) | (1 << k))
    best, ties = 0, 0
    for subset in range(1 << n):
        if any(subset & block == block for block in forbidden):
            continue
        if subset.bit_count() > best.bit_count():
            best, ties = subset, 1
        elif subset.bit_count() == best.bit_count():
            ties += 1
    attained = base + tuple(p for i, p in enumerate(free) if best & (1 << i))
    check_points(attained, 52 + best.bit_count(), label + " maximizer")
    print(f"{label}: {n} free cells, {1 << n:,} subsets, maximum {len(attained)}, "
          f"maximizing subsets = {ties}.")
    return len(attained)


def main():
    shapes = shape_list(EARLY / "QuadData.lean")
    require(shapes == shape_list(MIDDLE / "QuadData.lean"),
            "The two versions of QuadData.lean disagree on the normalized patterns")
    for i, (layers, n, expected) in enumerate(CASES):
        for j, masks in enumerate(shapes):
            label = f"Layers {layers}, pattern {j}"
            value = exact_extension(masks, layers, n, label)
            require(value == expected, f"{label}: expected {expected}, got {value}")
        witness(MIDDLE / "FourLower.lean", f"witness{i}", expected, layers)
    witness(EARLY / "Witness.lean", "nishida74", 74)
    print("Verified ten fixed-pattern optima and six witnesses. "
          "The reduction to the two patterns is checked separately in Lean.")


if __name__ == "__main__":
    main()
