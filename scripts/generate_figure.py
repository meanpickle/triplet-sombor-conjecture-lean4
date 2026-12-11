"""
Generate publication-quality vector PDF figure (fig_tso_extremal.pdf) for the paper.
"""
import itertools
import math
import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt


def tso_complete_bipartite(a: int, b: int) -> float:
    return (a * b / 2.0) * (
        (b - 1) * math.sqrt(b * b + 2 * a * a)
        + (a - 1) * math.sqrt(a * a + 2 * b * b)
    )


def W_envelope(n: int, a: int) -> float:
    s = n / 2.0
    u = (s - a) ** 2
    return math.sqrt(3.0) * (s - 1.0) * (s * s - u) * math.sqrt(s * s + u)


def tso_graph(n: int, edges: list[tuple[int, int]]) -> float:
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    deg = [len(adj[v]) for v in range(n)]
    total = 0.0
    for u, v, w in itertools.combinations(range(n), 3):
        if (v in adj[u]) + (w in adj[u]) + (w in adj[v]) >= 2:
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


def main() -> None:
    out_dir = r"d:\desktop\2026深spr\gemini\数学\paper"
    os.makedirs(out_dir, exist_ok=True)

    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 10,
        "axes.labelsize": 10.5,
        "axes.titlesize": 11,
        "legend.fontsize": 8.5,
    })

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.2))

    # Panel (a): n = 6 exhaustive triangle-free landscape vs Delta(G) and Theorem 1 envelope
    n6 = 6
    pairs = list(itertools.combinations(range(n6), 2))
    seen_pts = set()
    for m in range(len(pairs) + 1):
        for edges in itertools.combinations(pairs, m):
            if not is_triangle_free(n6, list(edges)):
                continue
            deg = [0] * n6
            for u, v in edges:
                deg[u] += 1
                deg[v] += 1
            delta = max(deg)
            val = round(tso_graph(n6, list(edges)), 5)
            seen_pts.add((delta, val))

    deltas_pts = [p[0] for p in seen_pts]
    vals_pts = [p[1] for p in seen_pts]
    ax1.scatter(deltas_pts, vals_pts, color="#4C72B0", alpha=0.7, s=26, zorder=3, label="Triangle-free graphs ($n=6$)")

    d_curve = list(range(2, n6))
    env_curve = [tso_complete_bipartite(d, n6 - d) for d in d_curve]
    ax1.plot(d_curve, env_curve, "o--", color="#C44E52", lw=1.6, markersize=6, zorder=4,
             label=r"Degree bound $\mathrm{TSO}(K_{\Delta, 6-\Delta})$ (Thm. 1)")
    ax1.scatter([3], [tso_complete_bipartite(3, 3)], color="#DD8452", edgecolors="black",
                s=90, marker="*", zorder=5, label=r"Unique maximizer $K_{3,3}$")
    ax1.set_xlabel(r"Maximum degree $\Delta(G)$")
    ax1.set_ylabel(r"Triplet Sombor index $\mathrm{TSO}(G)$")
    ax1.set_title(r"(a) Exhaustive triangle-free landscape ($n=6$)")
    ax1.set_xticks(range(0, n6))
    ax1.grid(True, linestyle=":", alpha=0.5)
    ax1.legend(loc="upper left", frameon=True)

    # Panel (b): Complete bipartite profile F_n(a) vs analytic upper envelope W(s, (s-a)^2) for n = 15
    n15 = 15
    a_vals = list(range(1, n15))
    f_vals = [tso_complete_bipartite(a, n15 - a) for a in a_vals]
    a_fine = [1.0 + 0.05 * i for i in range(int((n15 - 2) / 0.05) + 1)]
    w_fine = [W_envelope(n15, a) for a in a_fine]

    ax2.plot(a_fine, w_fine, "-", color="#55A868", lw=1.6, label=r"Analytic envelope $W(n/2, (n/2-a)^2)$")
    ax2.plot(a_vals, f_vals, "s-", color="#4C72B0", lw=1.5, markersize=5, label=r"$F_{15}(a) = \mathrm{TSO}(K_{a, 15-a})$")
    ax2.scatter([7, 8], [tso_complete_bipartite(7, 8), tso_complete_bipartite(8, 7)],
                color="#C44E52", edgecolors="black", s=75, zorder=5, label=r"Balanced maxima $K_{7,8} \cong K_{8,7}$")
    ax2.set_xlabel(r"Part size $a$")
    ax2.set_ylabel(r"Triplet Sombor index")
    ax2.set_title(r"(b) Bipartite profile and envelope ($n=15$)")
    ax2.set_xticks(range(1, n15, 2))
    ax2.grid(True, linestyle=":", alpha=0.5)
    ax2.legend(loc="lower center", frameon=True)

    plt.tight_layout()
    out_pdf = os.path.join(out_dir, "fig_tso_extremal.pdf")
    plt.savefig(out_pdf, bbox_inches="tight")
    print("Saved figure:", out_pdf)


if __name__ == "__main__":
    main()
