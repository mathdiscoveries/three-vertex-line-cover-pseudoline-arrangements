"""Check the integer grids by intersecting projective lines exactly."""

# Standard Library
from itertools import combinations
from math import gcd

# First Party
from ouropen_emit import Emitter


def meet(first, second):
    a, b, c = first
    d, e, f = second
    point = (b*f - c*e, c*d - a*f, a*e - b*d)
    divisor = gcd(*point)
    if not divisor:
        raise ValueError(f'Repeated line {first} and {second}')
    if next(x for x in point if x) < 0:
        divisor = -divisor
    return tuple(x // divisor for x in point)


def grid(cap):
    half = (cap - 2) // 2
    values = range(cap - 1) if cap % 2 else range(-half, half + 1)
    signs = () if cap == 2 else (1,) if cap % 2 else (1, -1)
    return ([(1, 0, -i) for i in values] + [(0, 1, -i) for i in values]
            + [(s, -1, 0) for s in signs] + [(0, 0, 1)])


def count(cap):
    lines = grid(cap)
    on = {line: set() for line in lines}
    for a, b in combinations(lines, 2):
        point = meet(a, b)
        on[a].add(point)
        on[b].add(point)
    centers = {(1, 0, 0), (0, 1, 0), (0, 0, 1)}
    union = set.union(*on.values())
    assert centers <= union and not set.intersection(*on.values())
    assert all(centers & pts for pts in on.values())
    assert max(map(len, on.values())) == cap
    assert len(lines) == (3 if cap == 2 else 2*cap + 1 - cap % 2)
    return len(union)


def check_diagonals():
    U = {-1, 0, 1}
    D = {-1, 1}
    assert all(d*x in U for d in D for x in U)
    assert len(U) + 1 == 4
    assert len(D) + 2 == 4
    assert 2*len(U) + len(D) + 1 == 9
    expected = {(1, 0, -x) for x in U} | {(0, 1, -y) for y in U}
    expected.update((d, -1, 0) for d in D)
    expected.add((0, 0, 1))
    assert set(grid(4)) == expected


def main():
    check_diagonals()
    out = Emitter()
    totals = {k: count(k) for k in range(2, 21)}
    out.check('grid_at_four', totals[4] == 13)
    out.emit('grid_vertices', totals[4], note='Distinct vertices at cap four')
    out.emit('caps_checked', len(totals), note='Integer grids tested')
    out.save()


if __name__ == '__main__':
    main()
