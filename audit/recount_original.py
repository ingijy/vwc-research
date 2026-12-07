"""Independently recount the two witnesses directly from vwc_research_archive.zip.

Usage: python vwc_recount.py vwc_research_archive.zip
Requires Python 3.10+ and the standard library. The archive is read in memory.
"""

import argparse
import hashlib
import json
from collections import defaultdict
from functools import cache
from math import prod
from zipfile import ZipFile


# Targets printed in the manuscript. Only compare them after counting from the edges.
TARGETS = {
    "witness_lc": {
        "order": 1366, "edges": 66095, "alpha": 683, "lc_failures": [324],
        "strict_dips": [], "unimodal_allowing_plateaus": True, "index": 324,
        "floors": [496250],
    },
    "witness_unimodal": {
        "order": 1390, "edges": 85935, "alpha": 695, "lc_failures": [368, 369],
        "strict_dips": [369], "unimodal_allowing_plateaus": False, "index": 369,
        "floors": [4826561, 16383603],
    },
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def members(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def check_manifest(archive):
    root = "research_vwc/"
    manifest = root + "SHA256SUMS"
    names = [entry.filename for entry in archive.infolist() if not entry.is_dir()]
    require(len(names) == len(set(names)), "Duplicate member in archive")
    require(manifest in names, "Missing SHA256SUMS")
    recorded = set()
    for line in archive.read(manifest).decode().splitlines():
        digest, name = line.split("  ", 1)
        path = root + name
        require(path not in recorded, f"Duplicate manifest entry: {name}")
        recorded.add(path)
        require(hashlib.sha256(archive.read(path)).hexdigest() == digest, f"Hash mismatch: {name}")
    require(recorded == set(names) - {manifest}, "Manifest coverage differs from archive")
    print(f"Matched all {len(recorded)} manifest entries.")


def read_graph(archive, folder):
    vertices = [int(v) for v in archive.read(folder + "vertices.txt").split()]
    n = len(vertices)
    require(n > 0 and n % 2 == 0 and vertices == list(range(n)), "Unexpected vertex labels")
    graph = [0] * n
    edge_count = 0
    for line in archive.read(folder + "edges.tsv").splitlines():
        u, v = map(int, line.split())
        require(0 <= u < n and 0 <= v < n and u != v, "Invalid edge")
        require(not graph[u] & (1 << v), "Duplicate edge")
        graph[u] |= 1 << v
        graph[v] |= 1 << u
        edge_count += 1
    return graph, edge_count


def check_graph_properties(graph):
    n = len(graph)
    colours = [-1] * n
    colours[0] = 0
    pending = [0]
    while pending:
        u = pending.pop()
        for v in members(graph[u]):
            if colours[v] == -1:
                colours[v] = 1 - colours[u]
                pending.append(v)
            require(colours[u] != colours[v], "Graph is not bipartite")
    require(-1 not in colours, "Graph is disconnected")

    # If a maximal independent set omitted both ends of a matched edge,
    # it would contain a neighbour of each end. Check that these cannot coexist.
    m = n // 2
    for x in range(m):
        y = x + m
        require(graph[x] & (1 << y), "Expected perfect matching missing")
        neighbours_of_y = graph[y] & ~(1 << x)
        for z in members(graph[x] & ~(1 << y)):
            require(neighbours_of_y & ~graph[z] == 0, "Maximal-set condition failed")
    return sum(1 << v for v in range(n) if colours[v] == 0)


def coefficients(graph, colour_class):
    n = len(graph)
    whole = (1 << n) - 1
    digit_bits = n + 1
    base = 1 << digit_bits
    leaves = sum(1 << v for v in range(n) if graph[v].bit_count() == 1)
    centres = {graph[v].bit_length() - 1 for v in members(leaves)}
    groups = defaultdict(list)
    for v in centres:
        groups[graph[v] & ~leaves].append(v)
    require(groups, "Expected leaf centres missing")
    common, group = max(groups.items(), key=lambda item: (len(item[1]), item[0].bit_count()))
    separator = sum(1 << v for v in group)
    require(common and not common & separator, "Expected a nonempty complete bipartite separator")

    def component(mask):
        frontier = mask & -mask
        visited = frontier
        while frontier:
            adjacent = 0
            for v in members(frontier):
                adjacent |= graph[v]
            frontier = adjacent & mask & ~visited
            visited |= frontier
        return visited

    @cache
    def edgeless(size):
        return (1 + base) ** size

    @cache
    def evaluate(mask):
        if not mask:
            return 1
        isolates = sum(1 << v for v in members(mask) if not graph[v] & mask)
        if isolates:
            return edgeless(isolates.bit_count()) * evaluate(mask ^ isolates)
        parts = []
        rest = mask
        while rest:
            part = component(rest)
            parts.append(part)
            rest ^= part
        if len(parts) > 1:
            return prod(evaluate(part) for part in parts)
        left = mask & colour_class
        right = mask ^ left
        if all(graph[v] & right == right for v in members(left)):
            return edgeless(left.bit_count()) + edgeless(right.bit_count()) - 1

        # I(G) = I(G-v) + x I(G-N[v]). Any choice of v gives the same result.
        v = max(members(mask), key=lambda u: (u in centres, (graph[u] & mask).bit_count()))
        without_v = mask ^ (1 << v)
        return evaluate(without_v) + (evaluate(without_v & ~graph[v]) << digit_bits)

    # All edges between "separator" and "common" exist. Every independent
    # set avoids one side, with sets avoiding both counted twice.
    total = (evaluate(whole & ~separator) + evaluate(whole & ~common)
             - evaluate(whole & ~(separator | common)))
    evaluate.cache_clear()

    # Each coefficient is at most the number of all vertex subsets, 2**n.
    # Thus every base-2**(n+1) digit is exactly one coefficient.
    require(total > 0, "Nonpositive independent-set evaluation")
    result = []
    while total:
        result.append(total & (base - 1))
        total >>= digit_bits
    return result


def verify_witness(archive, name, target):
    folder = f"research_vwc/data/{name}/"
    graph, edges = read_graph(archive, folder)
    side = check_graph_properties(graph)
    s = coefficients(graph, side)
    m = len(s) - 1
    require(m == len(graph) // 2, f"{name}: degree disagrees with perfect matching")
    internal = range(1, m)
    failures = [k for k in internal if s[k - 1] * s[k + 1] > s[k] ** 2]
    dips = [k for k in internal if s[k - 1] > s[k] < s[k + 1]]
    peaks = [k for k in internal if s[k - 1] < s[k] > s[k + 1]]
    maximum = max(s)
    maxima = [j for j, val in enumerate(s) if val == maximum]
    first_peak = maxima[0]
    unimodal = (all(s[j] <= s[j + 1] for j in range(first_peak))
                and all(s[j] >= s[j + 1] for j in range(first_peak, m)))

    summary = {"order": len(graph), "edges": edges, "alpha": m, "lc_failures": failures,
               "strict_dips": dips, "unimodal_allowing_plateaus": unimodal}
    for key, value in summary.items():
        require(value == target[key], f"{name}: manuscript target differs at {key}")
    k = target["index"]
    a, b, c = s[k - 1:k + 2]
    defect = a * c - b * b
    local = {"index": k, "s_previous": a, "s_at": b, "s_next": c,
             "lc_defect": defect, "left_minus_center": a - b, "right_minus_center": c - b}
    scale = 10 ** 12
    if name == "witness_lc":
        floors = [scale * defect // (b * b)]
    else:
        floors = [scale * (a - b) // b, scale * (c - b) // b]
    require(floors == target["floors"], f"{name}: printed margins differ")
    certificate = json.loads(archive.read(folder + "certificate.json"))
    for key, value in dict(summary, coefficients=s, global_maxima=maxima, local=local).items():
        require(certificate[key] == value, f"{name}: certificate differs at {key}")
    print(f"{name}: {len(graph)} vertices, {edges} edges, alpha {m}, {len(s)} coefficients")
    print(f"  LC failures {failures}, strict dips {dips}, local peaks {peaks}, global maxima {maxima}")
    print(f"  unimodal {unimodal}, printed margins at k={k}: {floors}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", help="path to vwc_research_archive.zip")
    args = parser.parse_args()
    with ZipFile(args.archive) as archive:
        check_manifest(archive)
        for name, target in TARGETS.items():
            verify_witness(archive, name, target)


if __name__ == "__main__":
    main()
