"""Independent finite checks using translates of the literal tile (Python 3).

Run in this directory: python check.py
No third-party packages or Lean build products are used.
"""
from collections import Counter
from itertools import combinations
from math import comb


def tile(q, b, m):
    k = b - q
    return tuple(range(k + 1)) + tuple(k + j*b for j in range(1, m + 1))


def anchored(points, width, size, cyclic):
    """Enumerate size-element sets containing 0 with disjoint translates.

    The interval is [0,width). On a circle conflicts wrap at its right edge.
    A tile overlapping its own periodic copy disqualifies every center.
    """
    moves = {a - b for a in points for b in points if a != b}
    if cyclic and any(d % width == 0 for d in moves):
        return
    allowed = (1 << width) - 1
    conflicts = []
    for x in range(width):
        other = ({(x + d) % width for d in moves} if cyclic
                 else {x + d for d in moves if 0 <= x + d < width})
        conflicts.append(sum(1 << y for y in other))

    def extend(chosen, candidates):
        remaining = size - len(chosen)
        if remaining == 0:
            yield chosen
            return
        while candidates.bit_count() >= remaining:
            first = candidates & -candidates
            x = first.bit_length() - 1
            candidates ^= first
            yield from extend(chosen + (x,), candidates & ~conflicts[x])

    yield from extend((0,), (allowed ^ 1) & ~conflicts[0])


def compositions(total, length):
    for cuts in combinations(range(1, total), length - 1):
        edges = (0,) + cuts + (total,)
        yield tuple(y - x for x, y in zip(edges, edges[1:]))


def encode(parts, b):
    x = 0
    positions = [x]
    for u in parts[:-1]:
        x += b*u - 1
        positions.append(x)
    return tuple(positions)


def run():
    totals = Counter()
    for q in range(2, 7):
        for b in range(q + 1, q + 6):
            for m in range(q - 1, q + 3):
                period = (m + 2)*b - q
                points = tile(q, b, m)
                predicted = {encode(u, b) for u in compositions(m + 2, q)}
                actual = set(anchored(points, period, q, True))
                assert actual == predicted, (q, b, m, "circle")
                assert len(actual) == comb(m + 1, q - 1)
                tight = 0
                for config in anchored(points, period + 1, q + 1, False):
                    assert config[-1] == period, (q, b, m, config)
                    assert config[:-1] in predicted, (q, b, m, "equality", config)
                    tight += 1
                assert tight == len(predicted), (q, b, m, "missing line example")
                for extra in range(1, b):
                    width = period + extra
                    observed = set(anchored(points, width, q, True))
                    if q == 2 or extra == b - 1:
                        motif = tuple(i*(b-1) for i in range(q))
                        target = {tuple(sorted((x - root) % width for x in motif))
                                  for root in motif}
                    else:
                        target = set()
                    assert observed == target, (q, b, m, extra, "shifted periods")
                    totals["shifted_circles_checked"] += 1
                    totals["empty_shifted_circles"] += int(not observed)
                    totals["shifted_anchored_packings"] += len(observed)
                totals["parameter_triples"] += 1
                totals["anchored_circle_extremizers"] += len(actual)
                totals["tight_line_windows"] += tight
    for key, value in sorted(totals.items()):
        print(f"{key} = {value}")
    example = [len(list(anchored(tile(3, 6, 3), length, 3, True)))
               for length in range(27, 33)]
    assert example == [6, 0, 0, 0, 0, 3]
    # A separate test for the published illustration places every occupied site
    # explicitly instead of using the pairwise difference table.
    seven = tile(3, 6, 3)
    for length, expected in zip(range(27, 33), example):
        seen = 0
        for x, y in combinations(range(1, length), 2):
            used = {(a+s) % length for a in (0, x, y) for s in seven}
            seen += len(used) == 3*len(seven)
        assert seen == expected, (length, seen, expected)
    short_period_tile = tile(4, 6, 6)
    assert len({x % 11 for x in short_period_tile}) == len(short_period_tile)
    print("example q=3, b=6, m=3, L=27..32:", example)


if __name__ == "__main__":
    run()
