"""Independent review: enumerate occupied sites modulo L using Python 3.10+.

The search compares actual tile footprints. It never uses the difference set,
window bound, encoded compositions, or the predicted answer to prune a search.
"""

import json
from collections import Counter
from itertools import accumulate, product
from math import comb


def tile(q, b, m):
    return tuple(accumulate([1] * (b - q) + [b] * m, initial=0))


def rooted_placements(points, length, size):
    """List every sorted placement containing site 0, with exactly size tiles."""
    if size * len(points) > length:
        return
    sites = {(point % length) for point in points}
    if len(sites) != len(points):
        return
    masks = [sum(1 << ((center + site) % length) for site in sites)
             for center in range(length)]

    def place(chosen, occupied, choices):
        missing = size - len(chosen)
        if missing == 0:
            yield chosen
            return
        for index in range(len(choices) - missing + 1):
            center = choices[index]
            taken = occupied | masks[center]
            if missing == 1:
                yield (*chosen, center)
            else:
                rest = [y for y in choices[index + 1:] if not taken & masks[y]]
                if len(rest) >= missing - 1:
                    yield from place((*chosen, center), taken, rest)

    choices = [s for s in range(1, length) if not masks[0] & masks[s]]
    yield from place((0,), masks[0], choices)


def gaps(centers, length):
    return tuple(b - a for a, b in zip(centers, (*centers[1:], length)))


def translation_class(centers, length):
    return min(tuple(sorted((site - root) % length for site in centers))
               for root in centers)


def audit_first_lengths():
    stats = Counter()
    bounds = {"q": [2, 8], "b_minus_q": [1, 6], "m_minus_q": [-1, 3]}
    for q, k, delta in product(range(2, 9), range(1, 7), range(-1, 4)):
        b, m = q + k, q + delta
        points = tile(q, b, m)
        period = (m + 2) * b - q
        stats["parameter_triples"] += 1
        stop = period + (3*b if q == 2 else b-1)
        for length in range(1, stop + 1):
            got = 0
            for centers in rooted_placements(points, length, q):
                got += 1
                word = gaps(centers, length)
                if length == period:
                    assert all((g + 1) % b == 0 for g in word)
                    assert sum((g + 1) // b for g in word) == m + 2
                if q >= 3 and length == period + b - 1:
                    assert word.count(b - 1) == q - 1
            where = (q, b, m, length, got)
            if length < period:
                assert got == 0, where
                stats["circles_below_minimum"] += 1
            elif length == period:
                assert got == comb(m + 1, q - 1), where
                stats["rooted_at_minimum"] += got
            elif q == 2:
                assert got > 0, where
                stats["two_center_lengths_above_minimum"] += 1
            elif length == period + b - 1:
                assert got == q, where
                stats["rooted_at_second_q_ge_3"] += got
            else:
                assert got == 0, where
                stats["excluded_lengths_inside_gap_q_ge_3"] += 1
            stats["circle_instances"] += 1
    return {"range": bounds, **dict(stats)}


def audit_general_periods():
    stats = Counter()
    for q, b, m, last in [(2, 3, 1, 30), (2, 4, 2, 32), (3, 4, 2, 38),
                          (3, 6, 3, 55), (4, 5, 3, 40), (4, 6, 6, 45)]:
        points = tile(q, b, m)
        period = (m + 2) * b - q
        for length in range(1, last + 1):
            for n in range(1, length // len(points) + 1):
                stats["parameter_length_size_triples"] += 1
                for xs in rooted_placements(points, length, n):
                    ws = [((i+q)//n)*length + xs[(i+q) % n] - xs[i] for i in range(n)]
                    excess = q*length - n*period
                    assert min(ws) >= period
                    assert sum(w-period for w in ws) == excess
                    assert sum(w > period for w in ws) <= excess
                    gs = gaps(xs, length)
                    encoded = (all(gs[(i+q) % n] == gs[i] and (gs[i]+1) % b == 0
                                   for i in range(n))
                               and sum((gs[i % n]+1) // b for i in range(q)) == m+2)
                    assert (excess == 0) == encoded, (q, b, m, n, length, xs)
                    stats["all_rooted_packings"] += 1
                    if excess == 0:
                        relation = "lt" if n < q else "gt" if n > q else "eq"
                        stats[f"equality_n_{relation}_q"] += 1
    assert stats["equality_n_gt_q"] and stats["equality_n_lt_q"]
    return dict(stats)


def example():
    # Independent from the rooted search too: try all unrooted triples of sites
    # by directly listing occupied residues and counting the size of their union.
    from itertools import combinations
    points = (0, 1, 2, 3, 9, 15, 21)
    rows = []
    for length in range(27, 33):
        legal = [xs for xs in combinations(range(length), 3)
                 if len({(x+s) % length for x in xs for s in points}) == 21]
        classes = sorted({translation_class(xs, length) for xs in legal})
        rows.append({"L": length, "all_distinct_center_subsets": len(legal),
                     "containing_zero": sum(0 in xs for xs in legal),
                     "up_to_translation": len(classes), "representatives": classes})
    assert [r["containing_zero"] for r in rows] == [6, 0, 0, 0, 0, 3]
    assert [r["up_to_translation"] for r in rows] == [2, 0, 0, 0, 0, 1]
    return rows


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all assertions are enabled.")
    report = {"first_lengths": audit_first_lengths(),
              "all_sizes_on_selected_rings": audit_general_periods(),
              "seven_site_example": example()}
    print(json.dumps(report, indent=2))
