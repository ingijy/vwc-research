"""Exact arithmetic and small labeled graph checks for the 72 and 76 bounds."""

from fractions import Fraction as Q
from itertools import combinations, product


def lc_slack(m, k):
    q = m - k + 1
    M = k - 1 + 2 * q - 2
    return 8 * q * (k + 1) * M * (M - 1) - k * (q - 1) * (3 * M - 2) ** 2


def uni_slack(m, k):
    q = m - k + 1
    M = k - 1 + 2 * q - 2
    F = 6 * k * k - (7 * m + 1) * k + 2 * m * (m + 1)
    return M * F + 2 * (q - 1) * (k - q)


def arithmetic():
    L = [(lc_slack(m, k), m, k) for m in range(2, 35) for k in range(1, m)]
    U = [(uni_slack(m, k), m, k) for m in range(2, 37) for k in range(1, m) if k >= m - k + 1]
    assert (len(L), len(U)) == (561, 306)
    assert [row for row in U if row[0] == 0] == [(0, 36, 21)]
    assert min(L) == (48, 2, 1), min(L)
    assert min(x for x in L if x[1] == 34) == (20144, 34, 17)
    assert min(U) == (0, 36, 21), min(U)
    for _, m, k in U:
        q = m - k + 1
        M = k - 1 + 2 * q - 2

        def F(mu, q=q, k=k, M=M):
            return (q - 1) * (3 * mu - 2 * q) - Q(2 * (q - 1), M) * (mu - q) - (k + 1) * mu

        assert F(q) < 0 and F(k) == -Q(uni_slack(m, k), M) <= 0
    assert [k for k in range(1, 35) if lc_slack(35, k) <= 0] == [17, 18]
    assert [k for k in range(1, 37) if k >= 38 - k and uni_slack(37, k) < 0] == [22]
    print(
        f"Arithmetic: {len(L)} LC ranks, {len(U)} U ranks (k >= q); minima {min(L)} and {min(U)}."
    )


def strengthened_arithmetic():
    LC_cases = {(35, k) for k in range(1, 35) if lc_slack(35, k) <= 0}
    U_cases = {(37, k) for k in range(1, 37) if k >= 38 - k and uni_slack(37, k) < 0}
    assert LC_cases == {(35, 17), (35, 18)} and U_cases == {(37, 22)}
    expected = {
        (35, 17): (Q(59177, 59280), Q(296036793, 297016664)),
        (35, 18): (Q(214369, 214776), Q(15000129, 15051800)),
        (37, 22): (-Q(92, 157), -Q(46, 81)),
    }
    for m, k in sorted(LC_cases | U_cases):
        r = k - 1
        q = m - r
        M = r + 2 * q - 2
        W = max(Q(3 * M, 4) + 1, 1 + Q((M - 1) * (q + 2), 2 * (q - 1)), Q(M, 2))
        assert W == Q(3 * M, 4) + 1 and q > 2 and r > 0
        p = 2 * (q - 1) / W
        H = Q(2 * (q - 1) * (q - 2), r)
        d = H / (H + q)
        c = (
            (3 * (q - 1) - p, 2 * q * (q - 1) - q * p),
            (3 * (q - 1) + d, 2 * q * (q - 1) + Q(17 * q, 9) * d),
        )
        assert all(b > 0 for a, b in c)
        if (m, k) in LC_cases:
            results = tuple(Q(k, k + 1) * a * a / (4 * b) for a, b in c)
            assert all(x < 1 for x in results)
        else:
            assert all(a > k + 1 for a, b in c)
            results = tuple(a * k - b - k * (k + 1) for a, b in c)
            assert all(x < 0 for x in results)
        assert results == expected[m, k]
        print(f"Extended exceptional rank m={m}, k={k}:", *(str(x) for x in results))


def matching_graphs(m):
    """All labeled graphs with matching (0,1),(2,3),... satisfying P.
    Cross edges between any two pairs are empty, a singleton, or a size-2 matching.
    """
    n = 2 * m
    edges = [
        [(2 * i + a, 2 * j + b) for a, b in product(range(2), repeat=2)]
        for i, j in combinations(range(m), 2)
    ]
    choices = ((), (0,), (1,), (2,), (3,), (0, 3), (1, 2))
    for sig in product(choices, repeat=len(edges)):
        N = [1 << (i ^ 1) for i in range(n)]
        for block, s in zip(edges, sig):
            for t in s:
                a, b = block[t]
                N[a] |= 1 << b
                N[b] |= 1 << a
        across = [N[i] ^ (1 << (i ^ 1)) for i in range(n)]
        if any(across[i] & across[i ^ 1] for i in range(0, n, 2)):
            continue
        if any(
            (N[j] & across[i ^ 1]) != across[i ^ 1]
            for i in range(0, n, 2)
            for j in range(n)
            if across[i] >> j & 1
        ):
            continue
        yield N


def graph_check(N):
    n = len(N)
    m = n // 2
    if any(N[i] == 1 << (i ^ 1) and N[i ^ 1] == 1 << i for i in range(0, n, 2)):
        return False
    ranks = [[] for _ in range(m + 1)]
    for s in product((0, 1, 2), repeat=m):
        mask = sum(1 << (2 * i + t - 1) for i, t in enumerate(s) if t)
        if any(mask >> j & 1 and N[j] & mask for j in range(n)):
            continue
        r = mask.bit_count()
        V = [j for j in range(n) if not (mask >> j & 1) and not (N[j] & mask)]
        D = len(V)
        q = m - r
        assert all(any(v in V for v in (2 * i, 2 * i + 1)) for i, t in enumerate(s) if t == 0)
        A = sum(bool(N[a] >> b & 1) for a, b in combinations(V, 2) if b != (a ^ 1))
        u = D - q
        L = u * (q - u) + 2 * A
        C = sum(2 for a, b in combinations(V, 2) if not (N[a] >> b & 1))
        assert C == (q - 1) * (3 * D - 2 * q) - L
        ranks[r].append((D, u, L, C))
    coeff = list(map(len, ranks))
    for r in range(m - 1):
        q = m - r
        M = r + 2 * q - 2
        su = sum(v[1] for v in ranks[r])
        sl = sum(v[2] for v in ranks[r])
        assert (2 * q - 2) * su <= M * sl
        k = r + 1
        assert sum(v[0] for v in ranks[r]) == k * coeff[k]
        assert sum(v[3] for v in ranks[r]) == k * (k + 1) * coeff[k + 1]
    assert all(coeff[k] ** 2 > coeff[k - 1] * coeff[k + 1] for k in range(1, m))
    return True


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Requires Python assertions. Remove -O and PYTHONOPTIMIZE.")
    arithmetic()
    strengthened_arithmetic()
    for m in range(2, 5):
        valid = checked = 0
        for N in matching_graphs(m):
            valid += 1
            checked += graph_check(N)
        assert (valid, checked) == {2: (7, 6), 3: (103, 84), 4: (3129, 2756)}[m]
        print(
            f"{2 * m} vertices: {valid} labeled fixed-matching P graphs, {checked} without a K2 component checked."
        )
