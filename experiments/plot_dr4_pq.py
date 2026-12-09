# -*- coding: utf-8 -*-
"""Generate evaluation plots from local C11 benchmark JSON."""
import json
import pathlib
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

EXP_DIR = pathlib.Path(__file__).resolve().parent
DATA = json.loads((EXP_DIR / "benchmark_results.json").read_text(encoding="utf-8"))

OUT_DIRS = []
if (EXP_DIR.parent / "paper").is_dir():
    d = EXP_DIR.parent / "paper" / "figures"
    d.mkdir(parents=True, exist_ok=True)
    OUT_DIRS.append(d)
if not OUT_DIRS or (EXP_DIR.parent / "figures").is_dir():
    d = EXP_DIR.parent / "figures"
    d.mkdir(parents=True, exist_ok=True)
    if d not in OUT_DIRS:
        OUT_DIRS.append(d)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 8.5,
    "axes.labelsize": 8.8,
    "axes.titlesize": 9.0,
    "legend.fontsize": 7.5,
    "xtick.labelsize": 8.0,
    "ytick.labelsize": 8.0,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})

rows = DATA["ring_scaling"]
r_vals = np.array([d["ring_r"] for d in rows], dtype=float)
obs_box_kib = np.array([d["obscura_box_bytes"] / 1024.0 for d in rows])
dr4_box_kib = np.array([d["dr4_box_bytes"] / 1024.0 for d in rows])
obs_sig_kib = np.array([d["obscura_sig_bytes"] / 1024.0 for d in rows])
dr4_sig_kib = np.array([d["dr4_sig_bytes"] / 1024.0 for d in rows])
dr4_ver_ms = np.array([d["dr4_verify_ms"] for d in rows])
obs_ver_mask = np.array([d["obscura_verify_ms"] > 0 for d in rows])

fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.05, 2.55), constrained_layout=True)

# Panel (a): Transport Box Footprint vs 32 KiB AVM Single-Box Limit
r_dense = np.arange(1, 368)
ax1.plot(r_dense, (1088 + 3104 * r_dense) / 1024.0, "--", color="#c0392b", lw=1.5,
         label="Obscura-PQ box (r <= 10)")
ax1.plot(r_dense, (9888 + 64 * r_dense) / 1024.0, "-", color="#1f618d", lw=1.7,
         label="Candidate DR4-PQ box (r <= 357)")
ax1.axhline(32.0, color="#2c3e50", ls=":", lw=1.2, label="AVM 32 KiB single-box cap")
ax1.scatter([10], [(1088 + 3104 * 10) / 1024.0], color="#c0392b", zorder=5, s=24)
ax1.scatter([357], [(9888 + 64 * 357) / 1024.0], color="#1f618d", zorder=5, s=24)
ax1.annotate("r_max = 10\n(31.38 KiB)", xy=(10, 31.38), xytext=(36, 20.0),
             fontsize=7.3, color="#922b21",
             arrowprops=dict(arrowstyle="->", color="#c0392b", lw=0.8))
ax1.annotate("r_max = 357\n(31.97 KiB)", xy=(357, 31.97), xytext=(222, 16.5),
             fontsize=7.3, color="#154360",
             arrowprops=dict(arrowstyle="->", color="#1f618d", lw=0.8))
ax1.set_xlim(1, 368)
ax1.set_ylim(0, 50)
ax1.set_xlabel("Ring Size r")
ax1.set_ylabel("Transport Box Payload (KiB)")
ax1.set_title("(a) Single-Box Transport Footprint")
ax1.grid(True, ls=":", alpha=0.5)
ax1.legend(loc="upper right", frameon=True)

# Panel (b): Signature Size (KiB) & Local C11 Verification Time (ms)
ax2.plot(r_vals[obs_ver_mask], obs_sig_kib[obs_ver_mask], "s--", color="#c0392b", lw=1.5, ms=4.5,
         label="Obscura-PQ sig (KiB, r <= 10)")
ax2.plot(r_vals, dr4_sig_kib, "o-", color="#1f618d", lw=1.7, ms=4.5,
         label="Candidate DR4-PQ sig (KiB)")
ax2.set_xscale("log", base=2)
ax2.set_xticks([2, 4, 8, 16, 32, 64, 128, 256])
ax2.get_xaxis().set_major_formatter(matplotlib.ticker.ScalarFormatter())
ax2.set_xlabel("Ring Size r (log2 scale)")
ax2.set_ylabel("Signature Size (KiB)", color="#154360")
ax2.set_ylim(0, 34)
ax2.grid(True, ls=":", alpha=0.5)

ax2b = ax2.twinx()
ax2b.plot(r_vals, dr4_ver_ms, "^-.", color="#1e8449", lw=1.4, ms=4.3,
          label="DR4-PQ C11 Verify (ms)")
ax2b.set_ylabel("Local C11 Verify Time (ms)", color="#196f3d")
ax2b.set_ylim(0, max(dr4_ver_ms) * 1.35)

lines1, labels1 = ax2.get_legend_handles_labels()
lines2, labels2 = ax2b.get_legend_handles_labels()
ax2.legend(lines1 + lines2, labels1 + labels2, loc="upper left", frameon=True)
ax2.set_title("(b) Signature Size & Local C11 Verify Time")

for out_dir in OUT_DIRS:
    fig.savefig(out_dir / "fig_dr4_pq_eval.pdf", bbox_inches="tight")
    fig.savefig(out_dir / "fig_dr4_pq_eval.png", dpi=300, bbox_inches="tight")
    print("SAVED_FIG_OK:", out_dir / "fig_dr4_pq_eval.pdf")
