"""Independently recount the two VWC witnesses from a ZIP or its project directory.

Usage: python vwc_recount.py VWC_research_v1.0.zip
       python vwc_recount.py .
Requires Python 3.10+ and the standard library.
"""

import argparse
import hashlib
import json
import re
from collections import defaultdict
from functools import cache
from math import prod
from pathlib import Path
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


def check_manifest(names, read):
    manifest = "SHA256SUMS"
    require(len(names) == len(set(names)), "Duplicate member in archive")
    require(manifest in names, "Missing SHA256SUMS")
    files = set(names) - {manifest}
    recorded = {}
    for line in read(manifest).decode("utf-8").splitlines():
        digest, name = line.split("  ", 1)
        require(name not in recorded, f"Duplicate manifest entry: {name}")
        require(re.fullmatch(r"[0-9a-f]{64}", digest), f"Invalid digest: {name}")
        recorded[name] = digest
    require(set(recorded) == files, f"Manifest file set differs: {sorted(files ^ set(recorded))}")
    for name, digest in recorded.items():
        require(hashlib.sha256(read(name)).hexdigest() == digest, f"Hash mismatch: {name}")
    print(f"Matched all {len(recorded)} manifest entries.")


def read_graph(read, folder):
    vertices = [int(v) for v in read(folder + "vertices.txt").split()]
    n = len(vertices)
    require(n > 0 and n % 2 == 0 and vertices == list(range(n)), "Unexpected vertex labels")
    graph = [0] * n
    edge_count = 0
    for line in read(folder + "edges.tsv").splitlines():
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


def verify_witness(read, name, target):
    folder = f"data/{name}/"
    graph, edges = read_graph(read, folder)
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
    if name == "witness_lc":
        require(failures, f"{name}: required log-concavity failure is absent")
    else:
        require(not unimodal, f"{name}: required nonunimodality is absent")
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
    certificate = json.loads(read(folder + "certificate.json"))
    for key, value in dict(summary, coefficients=s, global_maxima=maxima, local=local).items():
        require(key in certificate, f"{name}: missing certificate field {key}")
        require(json.dumps(certificate[key], sort_keys=True) == json.dumps(value, sort_keys=True),
                f"{name}: certificate differs at {key}")
    print(f"{name}: {len(graph)} vertices, {edges} edges, alpha {m}, {len(s)} coefficients")
    print(f"  LC failures {failures}, strict dips {dips}, local peaks {peaks}, global maxima {maxima}")
    print(f"  unimodal {unimodal}, printed margins at k={k}: {floors}")
    prefix = "Lc" if name == "witness_lc" else "Uni"
    macros = {"M": m, "N": len(graph), "Edges": edges, "K": k, "Prev": k - 1,
              "Next": k + 1, "Count": len(s)}
    if name == "witness_lc":
        macros["Floor"] = floors[0]
    else:
        macros["Left"], macros["Right"] = floors
    return {prefix + key: value for key, value in macros.items()}


def check_package(names, read):
    check_manifest(names, read)
    macros = {}
    for name, target in TARGETS.items():
        macros.update(verify_witness(read, name, target))
    source = read("report/witness_values.tex").decode("utf-8")
    for key, value in macros.items():
        pattern = r"^\\newcommand\{\\" + key + r"\}\{([0-9{},]+)\}$"
        definitions = re.findall(pattern, source, flags=re.MULTILINE)
        require(len(definitions) == 1, f"Expected one numeric paper macro: {key}")
        require(str(value) == definitions[0].replace("{,}", ""), f"Paper differs at {key}")
    print(f"Matched {len(macros)} numerical values in the manuscript source.")


def directory_members(root):
    """Count release files, excluding local caches and ordinary typesetting outputs."""
    generated = {"report/research_report" + ext for ext in
                 (".aux", ".log", ".out", ".toc", ".fls", ".fdb_latexmk", ".synctex.gz", ".pdf")}
    names = []
    for path in root.rglob("*"):
        relative = path.relative_to(root)
        if (".git" in relative.parts or "__pycache__" in relative.parts
                or path.name in {".DS_Store", "Thumbs.db"} or relative.as_posix() in generated):
            continue
        if path.is_file():
            names.append(relative.as_posix())
    return names


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path, help="research ZIP or extracted research_vwc directory")
    args = parser.parse_args()
    if args.archive.is_dir():
        check_package(directory_members(args.archive), lambda name: (args.archive / name).read_bytes())
        return
    with ZipFile(args.archive) as archive:
        root = "research_vwc/"
        paths = [item.filename for item in archive.infolist() if not item.is_dir()]
        require(all(path.startswith(root) for path in paths), "Expected one research_vwc directory")
        check_package([path[len(root):] for path in paths], lambda name: archive.read(root + name))


if __name__ == "__main__":
    main()
