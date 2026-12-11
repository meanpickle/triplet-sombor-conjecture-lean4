"""
Computational verification and benchmark comparisons for the resolution of
Conjecture 2 of Ding, Zuo, and Jahanbani (MATCH Commun. Math. Comput. Chem. 98 (2027) 457-476)
on the maximum Triplet Sombor Index (TSO) of triangle-free graphs.
"""
import itertools
import math


def tso(n: int, edges: list[tuple[int, int]]) -> float:
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    deg = [len(adj[v]) for v in range(n)]
    total = 0.0
    # Sum over all 3-subsets inducing a connected subgraph (>= 2 edges)
    for u, v, w in itertools.combinations(range(n), 3):
        e_cnt = (v in adj[u]) + (w in adj[u]) + (w in adj[v])
        if e_cnt >= 2:
            total += math.sqrt(deg[u] ** 2 + deg[v] ** 2 + deg[w] ** 2)
    return total


def is_triangle_free(n: int, edges: list[tuple[int, int]]) -> bool:
    adj = [set() for _ in range(n)]
    for u, v in edges:
        if adj[u] & adj[v]:
            return False
        adj[u].add(v)
        adj[v].add(u)
    return True


def tso_complete_bipartite(a: int, b: int) -> float:
    return (a * b / 2.0) * (
        (b - 1) * math.sqrt(b * b + 2 * a * a)
        + (a - 1) * math.sqrt(a * a + 2 * b * b)
    )


def verify_small_orders(max_n: int = 7) -> None:
    print("=== 1. Exhaustive Verification on All Triangle-Free Graphs (Connected & Disconnected) ===")
    for n in range(3, max_n + 1):
        p, q = n // 2, (n + 1) // 2
        turan_val = tso_complete_bipartite(p, q)
        pairs = list(itertools.combinations(range(n), 2))
        tf_count = 0
        eq_count = 0
        max_non_eq = -1.0
        for m in range(len(pairs) + 1):
            for edges in itertools.combinations(pairs, m):
                if not is_triangle_free(n, list(edges)):
                    continue
                tf_count += 1
                deg = [0] * n
                for u, v in edges:
                    deg[u] += 1
                    deg[v] += 1
                delta = max(deg) if deg else 0
                val = tso(n, list(edges))
                # Check Theorem 1 (degree-refined bound)
                if delta <= 1:
                    assert abs(val) < 1e-12
                else:
                    deg_bound = tso_complete_bipartite(delta, n - delta)
                    assert val <= deg_bound + 1e-9, f"Theorem 1 failed: {n}, {edges}"
                # Check Theorem 3 (balanced complete bipartite bound)
                assert val <= turan_val + 1e-9, f"Theorem 3 failed: {n}, {edges}"
                if abs(val - turan_val) < 1e-9:
                    eq_count += 1
                    # Verify edge count matches p*q (and since triangle-free, must be K_{p,q})
                    assert len(edges) == p * q
                else:
                    max_non_eq = max(max_non_eq, val)
        expected_aut = math.comb(n, p) if p != q else math.comb(n, p) // 2
        assert eq_count == expected_aut, f"Expected {expected_aut} labeled K_{{p,q}}, got {eq_count}"
        print(
            f"  n={n}: checked {tf_count:6d} labeled triangle-free graphs | "
            f"TSO(K_{{{p},{q}}}) = {turan_val:9.4f} | runner-up = {max_non_eq:9.4f} | "
            f"maximizers = {eq_count} (exact labeled copies of K_{{{p},{q}}})"
        )


def benchmark_notable_graphs() -> None:
    print("\n=== 2. Notable Non-Bipartite Maximal Triangle-Free & Molecular Graphs ===")
    # 1) Balanced C5 blow-up on n = 10 vertices: five parts of size 2
    c5_blowup_10 = []
    for i in range(5):
        j = (i + 1) % 5
        for u in [2 * i, 2 * i + 1]:
            for v in [2 * j, 2 * j + 1]:
                c5_blowup_10.append((u, v))
    # 2) Petersen graph (n = 10, 3-regular, triangle-free)
    petersen = (
        [(i, (i + 1) % 5) for i in range(5)]
        + [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
        + [(i, 5 + i) for i in range(5)]
    )
    # 3) Naphthalene molecular graph (n = 10, two fused hexagons)
    naphthalene = [
        (0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0),
        (2, 6), (6, 7), (7, 8), (8, 9), (9, 3)
    ]
    # 4) Groetzsch graph (Mycielskian of C5, n = 11, chromatic number 4, maximal triangle-free)
    groetzsch = [(i, (i + 1) % 5) for i in range(5)]
    for i in range(5):
        groetzsch.append((5 + i, (i + 1) % 5))
        groetzsch.append((5 + i, (i - 1) % 5))
        groetzsch.append((10, 5 + i))

    for name, n, edges in [
        ("Naphthalene (benzenoid PAH, n=10)", 10, naphthalene),
        ("Petersen graph (cubic cage, n=10)", 10, petersen),
        ("Balanced C_5 blow-up C_5[2,2,2,2,2] (n=10)", 10, c5_blowup_10),
        ("K_{4,6} (unbalanced complete bipartite, n=10)", 10, [(u, 4 + v) for u in range(4) for v in range(6)]),
        ("K_{5,5} (extremal Turan graph, n=10)", 10, [(u, 5 + v) for u in range(5) for v in range(5)]),
        ("Groetzsch graph (4-chromatic Mycielskian, n=11)", 11, groetzsch),
        ("K_{5,6} (extremal Turan graph, n=11)", 11, [(u, 5 + v) for u in range(5) for v in range(6)]),
    ]:
        assert is_triangle_free(n, edges)
        deg = [0] * n
        for u, v in edges:
            deg[u] += 1
            deg[v] += 1
        delta = max(deg)
        val = tso(n, edges)
        deg_bd = tso_complete_bipartite(delta, n - delta)
        tur_bd = tso_complete_bipartite(n // 2, (n + 1) // 2)
        print(f"  {name:48s}: Delta={delta}, TSO={val:9.4f} <= TSO(K_{{Delta,n-Delta}})={deg_bd:9.4f} <= TSO(K_{{p,q}})={tur_bd:9.4f}")


if __name__ == "__main__":
    verify_small_orders(6)
    benchmark_notable_graphs()
