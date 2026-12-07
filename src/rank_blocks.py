"""Rank two-phase block designs. Floating point is used only to order exact searches."""
import math

def metrics(block, x):
    """block lists the twin class sizes in a chain."""
    y = 1.0 + x
    value = 1 + sum(1 - y ** (-c) for c in block)
    deriv = sum(c * y ** (-c-1) for c in block)
    second = -sum(c * (c+1) * y ** (-c-2) for c in block)
    mean = x * deriv / value
    variance = mean + x*x * second / value - mean*mean
    return math.log(value), mean, variance

def estimate(block, x):
    la, ma, va = metrics(block, x)
    lb, mb, vb = metrics((1,), x)
    ratio = la / lb
    gap = ratio * mb - ma
    if gap <= 1e-9:
        return math.inf, ratio
    cost = sum(block) + ratio
    var = x / (1+x)**2 * cost + (va + ratio*vb)/2
    return 4 * var * cost / gap**2, ratio

def ranking(xs):
    from itertools import combinations_with_replacement
    rows = []
    for r in range(1,6):
        for block in combinations_with_replacement(range(1,8), r):
            for x in xs:
                est, ratio = estimate(block, x)
                rows.append((est, block, x, ratio))
    best = {}
    for row in sorted(rows):
        if row[1] not in best:
            best[row[1]] = row
    return list(best.values())[:12]

if __name__ == '__main__':
    for label,xs in [('unit tilt',[1]),('variable tilt',[i/16 for i in range(1,65)] + [5,6,8,10,12,16])]:
        print(label, '(heuristic only)')
        for est, block, x, ratio in ranking(xs):
            print(f'alpha_est={est:.3f} block={block} fugacity={x:g} b/a={ratio:.5f}')
