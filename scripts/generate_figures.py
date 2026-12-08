#!/usr/bin/env python3
"""Generate clean 3-panel publication Figure 1 for ARR-2026-2PKV0NF5DW8MTVFF v2."""
from __future__ import annotations

import json
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parent.parent
REPORT = json.loads((ROOT / "data" / "verification_report.json").read_text(encoding="utf-8"))
OUT_DIR = ROOT / "paper" / "figures"
OUT_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 8.5,
    "axes.titlesize": 9.2,
    "axes.labelsize": 8.5,
    "xtick.labelsize": 7.8,
    "ytick.labelsize": 7.8,
    "legend.fontsize": 7.5,
})

fig, axes = plt.subplots(1, 3, figsize=(12.2, 3.65), dpi=300)

# Panel (a): Nested R^18..R^23 Hierarchy & R^18 Hyperplane Barrier (56 vs 57)
ax = axes[0]
dims = [18, 19, 20, 21, 22, 23]
opt_lines = [57, 72, 90, 126, 176, 276]
nested_lines = [56, 72, 90, 126, 176, 276]
x = np.arange(len(dims))
w = 0.36
b1 = ax.bar(x - w / 2, nested_lines, w, color="#4C78A8", label="Nested Golay-Leech section")
b2 = ax.bar(x + w / 2, opt_lines, w, color="#F58518", label="Exact max N(d) (cos = 1/5)")
for i, (nl, ol) in enumerate(zip(nested_lines, opt_lines)):
    ax.text(x[i] - w / 2, nl + 5, str(nl), ha="center", va="bottom", fontsize=7.2, color="#2B4C7E")
    if i == 0:
        ax.text(x[i] + w / 2, ol + 5, str(ol), ha="center", va="bottom", fontsize=7.2, fontweight="bold", color="#B85A00")
ax.set_xticks(x)
ax.set_xticklabels([f"d={d}" for d in dims])
ax.set_ylabel("Equiangular lines (cos = 1/5)")
ax.set_ylim(0, 315)
ax.set_title("(a) Nested Chain 276->72 & R^18 Barrier")
ax.legend(loc="upper left", frameon=True)
ax.grid(axis="y", linestyle="--", alpha=0.35)

# Panel (b): Paley Galois-Trace Surplus 4*h*t*(t-1) - 1
ax = axes[1]
ps = [5, 13, 17, 29]
hs = [(p + 1) // 2 for p in ps]
xp = np.arange(len(ps))
for idx_t, (t_val, col, mk) in enumerate([(2, "#2CA02C", "o"), (3, "#1F77B4", "s"), (4, "#D62728", "^")]):
    gaps = [4 * h * t_val * (t_val - 1) - 1 for h in hs]
    ax.plot(xp, gaps, marker=mk, linewidth=1.7, markersize=5.2, color=col, label=f"t = {t_val}")
    for xi, g in zip(xp, gaps):
        if t_val == 2 or (t_val == 4 and xi in (0, 3)):
            ax.annotate(str(g), (xi, g), textcoords="offset points", xytext=(0, 5), ha="center", fontsize=7.0, color=col)
ax.set_yscale("log")
ax.set_xticks(xp)
ax.set_xticklabels([f"p={p}\n(h={(p+1)//2})" for p in ps])
ax.set_ylabel("Galois-trace gap 4ht(t-1) - 1")
ax.set_ylim(10, 2000)
ax.set_title("(b) Paley Galois-Trace Obstruction")
ax.legend(loc="upper left", frameon=True)
ax.grid(True, linestyle="--", alpha=0.35)

# Panel (c): Block-Clique Largest Invariant Factor (m=3: 2*b^2 vs 2*b^2*(b-1)/gcd(2,b))
ax = axes[2]
bs = [row["b"] for row in REPORT["block_clique_m3"]]
s_3b = [row["max_snf_3b"] for row in REPORT["block_clique_m3"]]
s_3b1 = [row["max_snf_3b1"] for row in REPORT["block_clique_m3"]]
ax.plot(bs, s_3b, marker="o", linewidth=1.8, color="#1F77B4", label="G(2b-1; b^3): 2b^2")
ax.plot(bs, s_3b1, marker="s", linewidth=1.8, color="#E45756", label="G(2b-1; b^3,1): 2b^2(b-1)/g1")
for bi, y1, y2 in zip(bs, s_3b, s_3b1):
    ax.annotate(str(y1), (bi, y1), textcoords="offset points", xytext=(0, -11), ha="center", fontsize=7.1, color="#1F77B4")
    ax.annotate(str(y2), (bi, y2), textcoords="offset points", xytext=(0, 5), ha="center", fontsize=7.1, color="#B22222")
ax.set_xticks(bs)
ax.set_xticklabels([f"b={b}\n(q={2*b-1})" for b in bs])
ax.set_ylabel("Largest SNF invariant factor")
ax.set_ylim(-24, 248)
ax.set_yticks([0, 50, 100, 150, 200])
ax.set_title("(c) Block-Clique SNF Parity Split (m=3)")
ax.legend(loc="upper left", frameon=True)
ax.grid(True, linestyle="--", alpha=0.35)

plt.tight_layout(pad=1.0)
fig.savefig(OUT_DIR / "fig1_equiangular_snf_v2.pdf", bbox_inches="tight")
fig.savefig(OUT_DIR / "fig1_equiangular_snf_v2.png", bbox_inches="tight", dpi=220)
plt.close(fig)
print("Saved Figure 1 PDF & PNG cleanly.")
