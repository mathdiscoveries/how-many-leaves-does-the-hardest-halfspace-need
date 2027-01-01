"""Independent finite checks for the zero-error, profile, size and depth theorems.

Truth tables are tuples in binary order, most significant bit first.
Errors in a profile are counts, never floating-point probabilities.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import ceil, comb, pi, sin

if not __debug__:
    raise SystemExit("Checks require assertions. Run without -O.")


@lru_cache(None)
def targets(d):
    """Enumerate all targets monotone and ordered in the given coordinates."""
    if d == 0:
        return ((0,), (1,))
    out = []
    for lo in targets(d - 1):
        for hi in targets(d - 1):
            # At a positive lo input, require hi there, and after
            # clearing each remaining one (shift it to the first bit).
            if all(hi[j] and all(hi[j & ~(1 << i)] for i in range(d - 1))
                   for j, value in enumerate(lo) if value):
                out.append(lo + hi)
    return tuple(out)


def threshold(d, m, k):
    return tuple(int((i >> (d - m)).bit_count() >= k) for i in range(1 << d))


def vote(d, m):
    return threshold(d, m, (m + 1) // 2)


@lru_cache(None)
def costs(f, ordered):
    """Minimum error count for every exact vector of internal node counts."""
    n = len(f).bit_length() - 1
    ans = {(0,) * n: min(sum(f), len(f) - sum(f))}
    for i in range(1 if ordered and n else n):
        flag = 1 << (n - 1 - i)
        children = [tuple(x for j, x in enumerate(f) if bool(flag & j) == bit)
                    for bit in (False, True)]
        left, right = (costs(child, ordered) for child in children)
        for a, x in left.items():
            for b, y in right.items():
                key = (1,) + tuple(l + r for l, r in zip(a, b))
                ans[key] = min(ans.get(key, len(f)), x + y)
    return ans


def le(p, q):
    return all(x <= y for x, y in zip(p, q))


@lru_cache(None)
def frontier(f):
    out = []
    points = sorted((e,) + a for a, e in costs(f, False).items())
    for p in points:
        if not any(le(q, p) for q in out):
            out.append(p)
    return tuple(out)


def covers(points, q):
    """Can a convex combination of points lie below q?

    Maximize total mass <= 1 under coordinate budgets q. The slack
    basis is feasible. Use rational tableau pivots with Bland's rule.
    """
    if any(le(p, q) for p in points):
        return True
    pts = [p for p in points if all(b or not a for a, b in zip(p, q))]
    if not pts:
        return False
    m, n = len(q) + 1, len(pts)
    rows = []
    for i, rhs in enumerate(q + (1,)):
        coeff = [p[i] if i < len(q) else 1 for p in pts]
        rows.append(list(map(Q, coeff + [int(i == j) for j in range(m)] + [rhs])))
    obj = list(map(Q, [-1] * n + [0] * (m + 1)))
    basis = list(range(n, n + m))
    while True:
        j = next((j for j, c in enumerate(obj[:-1]) if c < 0), None)
        if j is None:
            assert 0 <= obj[-1] <= 1
            return obj[-1] == 1
        _, _, i = min((row[-1] / row[j], basis[i], i)
                      for i, row in enumerate(rows) if row[j] > 0)
        basis[i] = j
        pivot = rows[i][j]
        rows[i] = [c / pivot for c in rows[i]]
        for row in rows + [obj]:
            if row is not rows[i] and row[j]:
                factor = row[j]
                row[:] = [x - factor * y for x, y in zip(row, rows[i])]


@lru_cache(None)
def leaves(f):
    """Deterministic and fractional minima at every integer error count."""
    best = {}
    for a, e in costs(f, False).items():
        best[e] = min(best.get(e, len(f) + 1), 1 + sum(a))
    pairs = sorted(best.items())
    ans = []
    for budget in range(len(f) // 2 + 1):
        det = min(l for e, l in pairs if e <= budget)
        frac = Q(det)
        for x, l in pairs:
            for y, r in pairs:
                if x < budget < y:
                    frac = min(frac, Q(l * (y - budget) + r * (budget - x), y - x))
        ans.append((det, frac))
    return ans


def depth(f, r):
    return min(e for a, e in costs(f, False).items() if not any(a[r:]))


def check_dimension(d):
    funcs = targets(d)
    thresholds = [threshold(d, d, k) for k in range(d + 2)]
    assert set(thresholds) <= set(funcs)
    benchmarks = leaves(vote(d, d))
    factor = 2 if d % 2 == 0 else 1
    depth_max = [0] * (d + 1)
    comparisons = 0
    for f in funcs:
        assert costs(f, False) == costs(f, True)
        for r in range(d + 1):
            depth_max[r] = max(depth_max[r], depth(f, r))
        for (t, w), (v, z) in zip(leaves(f), benchmarks):
            assert w <= factor * z
            assert t <= factor * v + d - 1
            assert t <= -(-w.numerator // w.denominator) + d - 1
        for h in thresholds:
            if abs(2 * sum(h) - len(f)) <= abs(2 * sum(f) - len(f)):
                for q in frontier(h):
                    assert covers(frontier(f), q), (d, f, h, q)
                    comparisons += 1
            else:
                constant = (min(sum(h), len(h) - sum(h)),) + (0,) * d
                assert not covers(frontier(f), constant)
    assert depth_max[d] == 0
    for r in range(d):
        s = d - r - int((d - r) % 2 == 0)
        m = r + s
        count = 0
        for j in range(r + 1):
            p = sum(comb(s, i) for i in range(s + 1) if i + j >= (m + 1) // 2)
            count += comb(r, j) * min(p, (1 << s) - p)
        assert depth_max[r] == depth(vote(d, m), r) == count << (d - m)
    if d % 2 == 0:
        e = ((1 << d) - comb(d, d // 2)) // 2
        assert benchmarks[e][1] == 1
        assert leaves(vote(d, d - 1))[e][1] == 2 - Q(1, d)
    print(f"d={d}: {len(funcs)} targets, {comparisons} profile comparisons")


def check_shadows():
    # Exhaust all families on each layer, retaining minimum shadows
    # by cardinality to test all admissible pairs of sizes.
    for n in range(2, 7):
        for k in range(1, n):
            layer = [x for x in range(1 << n) if x.bit_count() == k]
            c = len(layer)
            up, down = [1 << n] * (c + 1), [1 << n] * (c + 1)
            def visit(i, a, u, v):
                if i == c:
                    up[a] = min(up[a], u.bit_count())
                    down[a] = min(down[a], v.bit_count())
                    return
                visit(i + 1, a, u, v)
                visit(i + 1, a + 1, u | us[i], v | ds[i])
            us = [sum(1 << (x | (1 << j)) for j in range(n) if not x & (1 << j))
                  for x in layer]
            ds = [sum(1 << (x ^ (1 << j)) for j in range(n) if x & (1 << j))
                  for x in layer]
            visit(0, 0, 0, 0)
            for a in range(c + 1):
                for b in range(c + 1 - a):
                    assert up[a] * down[b] >= a * b
    print("Shadow products through ground-set size 6 passed")


@lru_cache(None)
def monotone(d):
    if not d:
        return ((0,), (1,))
    subs = monotone(d - 1)
    return tuple(a + b for a in subs for b in subs if le(a, b))


@lru_cache(None)
def exact_size(f):
    if all(f) or not any(f):
        return 1
    return min(sum(exact_size(tuple(x for j, x in enumerate(f)
                                    if bool(j & (1 << i)) == bit))
                   for bit in (False, True))
               for i in range(len(f).bit_length() - 1))


def check_zero():
    for d in range(1, 6):
        fs = monotone(d)
        assert len(fs) == [0, 3, 6, 20, 168, 7581][d]
        th = {threshold(d, d, k) for k in range(d + 2)}
        central = {threshold(d, d, k) for k in {(d + 1) // 2, (d + 2) // 2}}
        for f in fs:
            counts = [0] * (d + 1)
            for j, v in enumerate(f):
                counts[j.bit_count()] += v
            mu = [0] + [Q(x, comb(d, j)) for j, x in enumerate(counts)] + [1]
            b = sum((y - x) * comb(d + 1, j)
                    for j, (x, y) in enumerate(zip(mu, mu[1:])))
            l = exact_size(f)
            assert l <= b and (l == b) == (f in th)
            assert (l == comb(d + 1, (d + 1) // 2)) == (f in central)
    print("Zero-error classification for all monotone targets through d=5 passed")


def central(j):
    return comb(2 * j, j)


@lru_cache(None)
def cumulative(m):
    s = [Q(0)]
    for j in range(m + 1):
        s.append(s[-1] + Q(central(j) * central(m - j), 4**m))
    assert s[-1] == 1
    return s


def check_quantiles():
    for m in range(1, 121):
        row = cumulative(m)
        for p in range(1, m + 1):
            assert row[p] - cumulative(m + 1)[p] == Q(
                p * central(p) * central(m + 1 - p), (m + 1) * 4**(m + 1))
            q = m * sin(pi * float(row[p]) / 2)**2
            assert p - 1 < q < p
    print("Exact quantile recurrence and numerical cells through m=120 passed")


@lru_cache(None)
def ordered_curve(f):
    """Pairs of errors and leaves, pruning points worse in both coordinates."""
    best = {1: min(sum(f), len(f) - sum(f))}
    if best[1]:
        half = len(f) // 2
        for a, l in ordered_curve(f[:half]):
            for b, r in ordered_curve(f[half:]):
                best[l + r] = min(best.get(l + r, len(f)), a + b)
    points = []
    for l, e in sorted(best.items()):
        if not points or e < points[-1][0]:
            points.append((e, l))
    assert points[-1][0] == 0
    return tuple(reversed(points))


def hull(points):
    h = []
    for x, y in points:
        while len(h) >= 2:
            a, b = h[-2]
            c, d = h[-1]
            if (d - b) * (x - c) < (y - d) * (c - a):
                break
            h.pop()
        h.append((x, y))
    return tuple(h)


def randomized(h, x):
    if x >= h[-1][0]:
        return Q(h[-1][1])
    for (a, b), (c, d) in zip(h, h[1:]):
        if a <= x <= c:
            return b + Q(d - b, c - a) * (x - a)
    raise AssertionError("missing interpolation segment")


def deterministic(points, x):
    return min(l for e, l in points if e <= x)


def check_sizes(d):
    m, half = d // 2, 1 << (d - 1)
    v = ordered_curve(vote(d, d))
    w = v if d % 2 else ordered_curve(vote(d, d - 1))
    vh, wh = hull(v), hull(w)
    grid = set(range(half + 1))
    upper = []
    for e in range(half):
        diff = randomized(vh, e) - randomized(wh, e)
        end = randomized(vh, e + 1) - randomized(wh, e + 1)
        if diff * end < 0:
            grid.add(e + diff / (diff - end))
        p = next(i for i, x in enumerate(cumulative(m)) if x >= 1 - Q(e, half))
        # Use the stronger lower bound before replacing p by floor(m*t)+1.
        lower = 1 if p < 3 else Q(central(p - 2), 2 if d % 2 == 0 else 1)
        upper.append(central(p))
        assert lower <= randomized(vh, e) <= deterministic(v, e) <= upper[-1]
    if d > 6:
        return
    det = [max(deterministic(v, x), deterministic(w, x)) for x in range(half)]
    frac = {x: max(randomized(vh, x), randomized(wh, x)) for x in grid}
    funcs = targets(d)
    assert len(funcs) == [0, 3, 5, 10, 27, 119, 1173][d]
    assert vote(d, d) in funcs and (d % 2 or vote(d, d - 1) in funcs)
    for f in funcs:
        points = ordered_curve(f)
        h = hull(points)
        for e in range(half):
            l = deterministic(points, e)
            assert l <= det[e] <= upper[e], (d, e, f)
            b = (1 if d % 2 else 2) * randomized(vh, e)
            j = 0
            while central(j) < 2 * b:
                j += 1
            assert l <= ceil(b) + min(d - 1, 2 * j + 6)
        for x, budget in frac.items():
            assert randomized(h, x) <= budget, (d, x, f)
    print(f"d={d}: deterministic and randomized vote comparisons for {len(funcs)} targets passed")


def check_prices():
    f = tuple(int(sum(w for j, w in enumerate((2, 2, 3, 3)) if x & (1 << j)) >= 6)
              for x in range(16))
    assert f in targets(4)
    for g, expected in [(f, 6), (vote(4, 4), 5), (vote(4, 3), 5)]:
        assert min(e + sum(a * b for a, b in zip(counts, (3, 1, 0, 1)))
                   for counts, e in costs(g, False).items()) == expected
    print("Depth-price witness passed")


def check_linear_interval():
    # Exact DP at price half the level-n gain, with independent tie breaking.
    # Among optima, compare the least and greatest numbers of splits.
    for m in range(2, 35):
        for n in range(1, m):
            price = central(m - n)
            @lru_cache(None)
            def solve(depth, margin):
                if depth > 2 * m:
                    return 0, 0, 0
                a, b, c = solve(depth + 1, margin - 1)
                x, y, z = solve(depth + 1, margin + 1)
                reward = 0 if margin else 2 * central(m - depth // 2)
                net = a + x + reward - price
                return max(0, net), (1 + b + y if net > 0 else 0), (
                    1 + c + z if net >= 0 else 0)
            _, small, large = solve(0, 0)
            r = Q(central(m - n + 1), central(m - n))
            assert large - small >= 4 * (central(n - 1) - Q(central(n), 2) / r)
            solve.cache_clear()
    print("Vote linear interval checked by exact price DP through m=34")


def check_windows():
    # Forest for Q_K in integer units of 1/(2 * 4**(2*K)).
    # Use prices 0 and 1/2 per unit of normalized split count.
    for k in range(1, 21):
        unit = 2 * 4**(2*k)
        for charge in (0, 4**k):
            @lru_cache(None)
            def solve(depth, margin):
                if depth > 4*k or abs(margin) > 4*k - depth:
                    return (0, 0, 0)
                a, b, c = solve(depth + 1, margin - 1)
                x, y, z = solve(depth + 1, margin + 1)
                gain = 0 if margin else 2 * 4**(2*k - depth // 2)
                value = a + x + gain - charge
                # Among maximizing forests track least and greatest reward.
                return (max(0, value), b + y + gain if value > 0 else 0,
                        c + z + gain if value >= 0 else 0)
            trees = [solve(0, 2*i) for i in range(-2*k, 2*k + 1)]
            net, lo, hi = [sum(column) for column in zip(*trees)]
            if not charge:
                assert lo == hi == net == (2*k + 1) * unit
            else:
                assert lo <= k * unit and 4 * (hi - lo) >= unit
            solve.cache_clear()
    print("Finite forests for the leading factor through K=20 passed")


if __name__ == "__main__":
    check_zero()
    check_shadows()
    for d in range(1, 6):
        check_dimension(d)
    check_prices()
    check_quantiles()
    for d in range(1, 11):
        check_sizes(d)
    print("Finite vote bounds through d=10 passed")
    check_linear_interval()
    check_windows()
    print("All finite checks passed")

