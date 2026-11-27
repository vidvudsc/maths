"""Verify two explicit bijections and distinguish the remaining pair by walks."""
import json
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
direct = run_path(str(HERE.parent / "kendrick-conjecture-41" / "verify.py"))
build = direct["concrete_edges"]
reachable = direct["reachable"]


def young(base, multiplier):
    edges = build(base, multiplier)
    even = {v for v in edges if v is not None and v[0] == v[1]}
    odd = {v for v in edges if v is not None and v[::-1] in edges[v]}
    reverse = {v: set() for v in edges}
    for v, targets in edges.items():
        for w in targets:
            reverse[w].add(v)
    kept = reachable(reverse, even | odd)
    graph = {v: edges[v] & kept for v in kept}
    assert set(graph) - set().union(*graph.values()) == {None}
    return graph, even, odd


def node(value):
    return None if value is None else tuple(value)


def check():
    maps = json.loads((HERE / "maps.json").read_text())
    for g, k, h, l in ((173,54,337,54), (471,45,159,45)):
        left, even, odd = young(g,k)
        right, even2, odd2 = young(h,l)
        pairs = maps[str(g)]
        f = {node(a): node(b) for a,b in pairs}
        assert len(pairs) == len(f) == len(right)
        assert set(f) == set(left) and set(f.values()) == set(right)
        assert f[None] is None
        assert {f[v] for v in even} == even2 and {f[v] for v in odd} == odd2
        assert all({f[w] for w in left[v]} == right[f[v]] for v in left)
        print(f"{g},{k} and {h},{l}: verified bijection on {len(f)} vertices.")
    for g,k,expected in ((458,431,1),(459,436,0)):
        graph, even, _ = young(g,k)
        ends = [None]
        for _ in range(4):
            ends = [w for v in ends for w in graph[v]]
        count = sum(w in even for w in ends)
        assert count == expected
        print(f"{g},{k}: {count} four-edge walks from the start to an even pivot.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check()
