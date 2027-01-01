"""Finite checks and table values for the tree size of the hardest halfspace.

The script uses the standard library and the companion ouropen_emit.py, which
records checks and values in numbers.json. No proof relies on it.
  1. Exact enumeration of all ordered monotone targets on one to six bits:
     least leaf counts at every error, zero-error maxima, comparison with votes.
  2. The depth-price example with weights (3,3,2,2).
  3. Exact recurrence (9) and the arcsine cells (7), numbered as in the paper,
     for m up to 120.
  4. Randomized vote sizes in larger dimensions, by dynamic programming over
     depth and margin with a price for each split (floating point).
  5. Estimates 4^(-z) Q_K(z) of the periodic factor 4^(-z) F(z), for K = 9, 12.
"""
from fractions import Fraction
from functools import lru_cache
from math import ceil, comb, cos, floor, log2, pi, sin, sqrt

from ouropen_emit import Emitter


def central(j: int) -> int:
    return comb(2 * j, j)


def u(j: int) -> float:
    return central(j) / 4**j


# --- exact enumeration on one to six bits --------------------------------

@lru_cache(None)
def targets(d: int) -> tuple:
    """Truth tables that are monotone and ordered in the given coordinates."""
    if d == 0:
        return ((0,), (1,))
    out = []
    for lo in targets(d - 1):
        for hi in targets(d - 1):
            if all(hi[j] and all(hi[j & ~(1 << i)] for i in range(d - 1))
                   for j, value in enumerate(lo) if value):
                out.append(lo + hi)
    return tuple(out)


def vote(d: int, m: int) -> tuple:
    """The vote of the first m of d bits."""
    return tuple(int((i >> (d - m)).bit_count() >= (m + 1) // 2)
                 for i in range(1 << d))


@lru_cache(None)
def curve(f: tuple) -> tuple:
    """Undominated pairs (error count, leaves) of ordered trees for f."""
    best = {1: min(sum(f), len(f) - sum(f))}
    if best[1]:
        half = len(f) // 2
        for a, l in curve(f[:half]):
            for b, r in curve(f[half:]):
                best[l + r] = min(best.get(l + r, len(f)), a + b)
    points = []
    for l, e in sorted(best.items()):
        if not points or e < points[-1][0]:
            points.append((e, l))
    return tuple(reversed(points))


def least(points: tuple, errors: int) -> int:
    return min(l for e, l in points if e <= errors)


def mixed(points: tuple, errors: int) -> Fraction:
    """Least expected leaves of a mixture with this mean error count."""
    best = Fraction(least(points, errors))
    for x, l in points:
        for y, r in points:
            if x < errors < y:
                best = min(best, Fraction(l * (y - errors) + r * (errors - x),
                                          y - x))
    return best


def priced(f: tuple, prices: tuple) -> int:
    """Least mistakes plus split prices, over ordered trees."""
    stop = min(sum(f), len(f) - sum(f))
    if len(f) == 1:
        return 0
    half = len(f) // 2
    return min(stop, prices[0] + priced(f[:half], prices[1:])
               + priced(f[half:], prices[1:]))


# --- votes in larger dimensions ------------------------------------------

def vote_optimum(d: int, lam: float) -> tuple:
    """(advantage, splits) of the tree maximizing advantage - lam * splits."""
    m = d // 2
    odd = d % 2
    level = [0.0] * (m + 1)
    for j in range(m + 1):
        level[j] = u(m - j) / 4**j if odd else 2 * u(m - j) / 4**j
    start = 0 if odd else 1
    size = 2 * d + 7
    mid = d + 3
    below = [(0.0, 0.0, 0.0)] * size
    for depth in range(d - 1, -1, -1):
        row = [(0.0, 0.0, 0.0)] * size
        for s in range(-depth + start, depth + start + 1, 2):
            a = below[mid + s - 1]
            b = below[mid + s + 1]
            gain = level[(depth + start) // 2] if s == 0 else 0.0
            net = a[0] + b[0] + gain - lam
            if net > 0:
                row[mid + s] = (net, a[1] + b[1] + gain, a[2] + b[2] + 1)
        below = row
    _, gain, splits = below[mid + start]
    return gain + (0.0 if odd else u(m)), splits


def vote_rand_size(d: int, eps: float) -> float:
    """R_eps(V_d), by bisection on the split price and mixing.

    Error zero uses the exact binomial formula. For other errors the result is
    floating point. The paper uses it for errors between 0.025 and 0.475 at
    d <= 201, and the checks for multiples of 2^(-d) at d <= 10.
    """
    if eps == 0:
        return float(comb(d + 1, (d + 1) // 2))
    need = 1 - 2 * eps
    if d % 2 == 0 and need <= u(d // 2):
        return 1.0
    lo, hi = 4.0**(-d), 2.0          # low price: many splits
    good, bad = vote_optimum(d, lo), vote_optimum(d, hi)
    for _ in range(400):
        price = sqrt(lo * hi)
        if price in (lo, hi):
            break
        point = vote_optimum(d, price)
        if point[0] >= need:
            lo, good = price, point
        else:
            hi, bad = price, point
    share = (need - bad[0]) / (good[0] - bad[0])
    return 1 + bad[1] + share * (good[1] - bad[1])


def scale(d: int, eps: float) -> float:
    t = cos(pi * eps)**2
    return 2**(t * d) / sqrt(1 + t * d)


def least_index(m: int, eps: float) -> int:
    total, i = 0.0, 0
    while total < 1 - 2 * eps - 1e-15:
        total += u(i) * u(m - i)
        i += 1
    return i


# --- the finite problems Q_K ---------------------------------------------

@lru_cache(None)
def window(k: int, price: float) -> tuple:
    """(reward, cost) of the forest maximizing reward - price * cost."""
    top = 4 * k + 1
    size = 2 * top + 3
    mid = top + 1
    below = [(0.0, 0.0, 0.0)] * size
    for depth in range(4 * k, -1, -1):
        row = [(0.0, 0.0, 0.0)] * size
        reach = min(top, 8 * k)
        for s in range(-reach, reach + 1):
            if (s - depth) % 2:
                continue
            a = below[mid + s - 1]
            b = below[mid + s + 1]
            gain = 4.0**(k - depth // 2) if s == 0 and depth % 2 == 0 else 0.0
            net = a[0] + b[0] + gain - price
            if net > 0:
                row[mid + s] = (net, a[1] + b[1] + gain, a[2] + b[2] + 1)
        below = row
    roots = [below[mid + 2 * i] for i in range(-2 * k, 2 * k + 1)]
    return (sum(r[1] for r in roots) / 4**k, sum(r[2] for r in roots) / 4**k)


def q_value(k: int, z: float) -> float:
    need = k + z
    lo, hi = 1e-9, 4.0**(k + 1)
    good, bad = window(k, lo), window(k, hi)
    for _ in range(80):
        price = sqrt(lo * hi)
        point = window(k, price)
        if point[0] >= need:
            lo, good = price, point
        else:
            hi, bad = price, point
    share = (need - bad[0]) / (good[0] - bad[0])
    return bad[1] + share * (good[1] - bad[1])


def main() -> None:
    e = Emitter()

    # 1. All ordered monotone targets on one to six bits.
    total = 0
    even_vote_beaten = {}
    for d in range(1, 7):
        funcs = targets(d)
        total += len(funcs)
        half = 1 << (d - 1)
        full = curve(vote(d, d))
        less = curve(vote(d, d - 1)) if d > 1 else full
        worst = [max(least(curve(f), x) for f in funcs) for x in range(half)]
        e.check(f'zero_error_max_{d}', worst[0] == comb(d + 1, (d + 1) // 2))
        vote_sizes = [least(full, x) for x in range(half)]
        if d % 2:
            e.check(f'odd_vote_hardest_{d}', worst == vote_sizes)
        else:
            two = [max(a, least(less, x)) for x, a in enumerate(vote_sizes)]
            e.check(f'even_two_votes_hardest_{d}', worst == two)
            even_vote_beaten[d] = sum(w > a for w, a in zip(worst, vote_sizes))
        if d <= 5:
            factor = 1 if d % 2 else 2
            ok = all(mixed(curve(f), x) <= factor * mixed(full, x)
                     for f in funcs for x in range(half))
            e.check(f'randomized_factor_{d}', ok)
            ok = all(least(curve(f), x) <= ceil(mixed(curve(f), x)) + d - 1
                     for f in funcs for x in range(half))
            e.check(f'rounding_{d}', ok)
    e.emit('targets_total', total)
    e.check('even_vote_beaten_counts', even_vote_beaten == {2: 1, 4: 4, 6: 16},
            str(even_vote_beaten))

    # 2. Prices by depth: a halfspace that beats both votes.
    heavy = tuple(int(sum(w for j, w in enumerate((2, 2, 3, 3))
                          if x & (1 << j)) >= 6) for x in range(16))
    prices = (3, 1, 0, 1)
    values = [priced(f, prices) for f in (heavy, vote(4, 4), vote(4, 3))]
    e.check('depth_price_example', values == [6, 5, 5], str(values))

    # 3. The recurrence and the arcsine cells.
    rows = {}
    for m in range(1, 122):
        row = [Fraction(0)]
        for j in range(m + 1):
            row.append(row[-1] + Fraction(central(j) * central(m - j), 4**m))
        rows[m] = row
    e.check('full_mass', all(r[-1] == 1 for r in rows.values()))
    e.check('recurrence', all(
        rows[m][i] - rows[m + 1][i]
        == Fraction(i * central(i) * central(m + 1 - i),
                    (m + 1) * 4**(m + 1))
        for m in range(1, 121) for i in range(1, m + 1)))
    e.check('arcsine_cells', all(
        i - 1 < m * sin(pi * float(rows[m][i]) / 2)**2 < i
        for m in range(1, 121) for i in range(1, m + 1)))

    # 4. Vote sizes at d = 101 and the finite bounds.
    ratios = []
    d = 101
    for tag, eps in [('a', 0.05), ('b', 0.1), ('c', 0.2), ('d', 0.3),
                     ('e', 0.4), ('f', 0.45)]:
        t = cos(pi * eps)**2
        m = d // 2
        n = floor(m * t)
        p = least_index(m, eps)
        r = vote_rand_size(d, eps)
        low = max(1.0, central(n - 1) / 2 if n else 1.0)
        e.check(f'finite_bounds_{tag}',
                n + 1 <= p <= n + 2 and low <= r <= central(p))
        e.emit(f't_{tag}', t, fmt='.3f')
        e.emit(f'low_{tag}', log2(low), fmt='.1f')
        e.emit(f'size_{tag}', log2(r), fmt='.1f')
        e.emit(f'high_{tag}', log2(central(p)), fmt='.1f')
        e.emit(f'ratio_{tag}', r / scale(d, eps), fmt='.2f')
        ratios.append(r / scale(d, eps))
        if tag == 'b':
            e.emit('tenth_log', log2(r), fmt='.0f')
        if tag == 'e':
            e.emit('fifths_log', log2(r), fmt='.0f')
    e.emit('zero_log', log2(comb(d + 1, (d + 1) // 2)), fmt='.0f')
    e.check('scale_ratio_range', 1.0 < min(ratios) and max(ratios) < 1.5,
            str(ratios))
    for d in range(2, 11):
        half = 1 << (d - 1)
        points = curve(vote(d, d))
        ok = all(abs(vote_rand_size(d, x / (2 * half)) - mixed(points, x)) < 1e-9
                 for x in range(1, half))
        e.check(f'price_dp_agrees_{d}', ok)

    # 5. Estimates of the periodic factor by finite windows.
    grid = [i / 60 for i in range(60)]
    omega = [q_value(9, z) / 4**z for z in grid]
    other = [q_value(12, z) / 4**z for z in grid]
    drift = max(abs(a - b) for a, b in zip(omega, other))
    e.check('window_stable', drift < 1e-3, str(drift))
    e.emit('omega_min', min(other), fmt='.3f')
    e.emit('omega_max', max(other), fmt='.3f')
    e.emit('omega_zero', other[0], fmt='.3f')
    e.save()


if __name__ == '__main__':
    main()
