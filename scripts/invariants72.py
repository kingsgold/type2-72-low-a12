"""Exact integer invariants, coordinate symmetries and Type II weight enumerators."""
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb


def check(test, why):
    if not test:
        raise ValueError(why)


def geometry(words, n):
    # Column i is an incidence vector indexed by the minimum words, as a Python int.
    inc = [sum(1 << b for b, x in enumerate(words) if (x >> i) & 1) for i in range(n)]
    return [[(x & y).bit_count() for y in inc] for x in inc]


def hist(xs):
    return dict(sorted(Counter(xs).items()))


def invariants(words):
    m = geometry(words, 72)
    intersections = hist((x & y).bit_count() for x, y in combinations(words, 2))
    degrees = hist(m[i][i] for i in range(72))
    pairs = hist(m[i][j] for i, j in combinations(range(72), 2))
    check(set(intersections) <= {0, 2, 4, 6}, 'intersection violates self-duality or d=12')
    check(sum(intersections.values()) == comb(len(words), 2), 'intersection count')
    check(sum(d * f for d, f in degrees.items()) == 12 * len(words), 'degree sum')
    check(sum(d * f for d, f in pairs.items()) == 66 * len(words), 'pair-degree sum')
    check(sum(d * f for d, f in intersections.items()) ==
          sum(comb(d, 2) * f for d, f in degrees.items()), 'intersection sum')
    return dict(A12=len(words), intersections=intersections, degrees=degrees, pair_degrees=pairs)


def permute(x, p):
    return sum(1 << j for i, j in enumerate(p) if (x >> i) & 1)


def automorphisms(words, n, preserves_code):
    """Count coordinate permutations; use the co-incidence graph only for pruning.

    Paired individualization/refinement uses the same color dictionary on both
    copies, never float arithmetic or a digest. Check the actual blocks and the
    original code at every discrete leaf, even if the blocks don't span it.
    """
    w = geometry(words, n)
    blocks = set(words)
    stats = dict(nodes=0, branches=0, leaves=0, block_aut=0, code_aut=0, root_classes=[])
    stats['degree_and_sorted_codegree_types'] = len({
        (w[i][i], tuple(sorted(w[i][j] for j in range(n) if i != j))) for i in range(n)})

    def signature(colors, i):
        return colors[i], tuple(sorted((colors[j], w[i][j]) for j in range(n) if j != i))

    def search(a, b):
        stats['nodes'] += 1
        root = stats['nodes'] == 1
        while True:
            if Counter(a) != Counter(b):
                return
            classes = len(set(a))
            if root:
                stats['root_classes'].append(classes)
            if classes == n:
                stats['leaves'] += 1
                inv = {c: j for j, c in enumerate(b)}
                p = tuple(inv[c] for c in a)
                if {permute(x, p) for x in words} == blocks:
                    stats['block_aut'] += 1
                    if preserves_code(p):
                        stats['code_aut'] += 1
                return
            table = {}

            def refine(c):
                return [table.setdefault(signature(c, i), len(table)) for i in range(n)]

            u, v = refine(a), refine(b)
            if len(set(u)) == classes:
                if Counter(u) != Counter(v):
                    return
                a, b = u, v
                break
            a, b = u, v
        # Individualize one source point against every possible point in its cell.
        _, color = min((size, c) for c, size in Counter(a).items() if size > 1)
        i = a.index(color)
        for j in range(n):
            if b[j] == color:
                u, v = a.copy(), b.copy()
                u[i] = v[j] = max(a) + 1
                stats['branches'] += 1
                search(u, v)

    degrees = [w[i][i] for i in range(n)]
    search(degrees, degrees)
    return stats


def multiply(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x * y
    return out


def power(poly, n):
    out = [1]
    for _ in range(n):
        out = multiply(out, poly)
    return out


@cache
def krawtchouk(r, w):
    # [z^r] (1-z)^w (1+z)^(72-w)
    return sum((-1)**i * comb(w, i) * comb(72-w, r-i) for i in range(r + 1))


def gleason(a12):
    # x=1, t=y^4. F=1+14t+t^2; H=t(1-t)^4. Each new column starts at t^j.
    f = [1, 14, 1]
    h = [0] + power([1, -1], 4)
    result = [0] * 19
    coeffs = []
    for j, target in enumerate([1, 0, 0, a12]):
        base = multiply(power(f, 9 - 3*j), power(h, j))
        check(not any(base[:j]) and base[j] == 1, 'non-triangular basis')
        c = target - result[j]
        coeffs.append(c)
        for k, x in enumerate(base):
            result[k] += c * x
    check(coeffs == [1, -126, 3015, a12 - 4398], 'Gleason coefficients')
    check(result[4] == 197073 - 12 * (a12 - 4398), 'stated A16 formula')
    check(result == result[::-1] and min(result) >= 0 and sum(result) == 2**36,
          'invalid Gleason enumerator')
    for r in range(73):
        value = sum(a * krawtchouk(r, 4*i) for i, a in enumerate(result))
        check(value == (2**36 * result[r//4] if r % 4 == 0 else 0), f'MacWilliams at {r}')
    return coeffs, result
