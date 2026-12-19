#!/usr/bin/env python3
"""Regenerate all figures for the research paper and its companion introduction
directly from the certified result files in results/.

    figures/fig1_region_map.pdf           complete (gamma, k) cover + near-ball zoom
    figures/fig2_tail_and_margins.pdf     28-band R_tail(gamma) and 891-strip bridge margins
    figures/fig3_exact_spectrum_check.pdf 36-point exact spectrum vs certified bound B_cert
    intro/figures/fig1_shapes.pdf         equal-volume 4D oblate spheroid cross-sections
    intro/figures/fig2_pillars.pdf        simplified pillar map for general readers

Usage:
    python3 code/make_figures.py
"""
import json
import math
import re
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.patches import Ellipse, Patch, Rectangle  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
RES = ROOT / "results"

plt.rcParams.update({
    "font.family": "serif",
    "font.serif": ["Latin Modern Roman", "CMU Serif", "DejaVu Serif"],
    "mathtext.fontset": "cm",
    "font.size": 8.5,
    "axes.labelsize": 8.5,
    "axes.titlesize": 9.0,
    "legend.fontsize": 7.5,
    "xtick.labelsize": 8.0,
    "ytick.labelsize": 8.0,
})

GRAY = "#8c8c8c"
BLUE = "#2171b5"
TEAL = "#009999"
GREEN = "#1b7837"
ORANGE = "#d94801"
PURPLE = "#6a51a3"
RED = "#cb181d"
FILL_ALPHA = 0.30


def load_tail_bands():
    pat = re.compile(
        r"g=\[([0-9.]+),([0-9.]+)\] R0=([0-9.]+) .* min_margin=([0-9.]+)"
    )
    out = []
    for ln in (RES / "tail_28_O0.txt").read_text().splitlines():
        m = pat.match(ln.strip())
        if m:
            out.append((float(m.group(1)), float(m.group(2)), float(m.group(3)), float(m.group(4))))
    return out


def load_bridge_strips():
    pat = re.compile(
        r"cover g=\[([0-9.]+),([0-9.]+)\] k=\[([0-9.]+),([0-9.]+)\] NU=(\d+) "
        r"steps=(\d+) k_reached=([0-9.]+) min_dk=([0-9.]+) min_slack/k3=([0-9.]+)"
    )
    out = []
    for ln in (RES / "bridge_891_O0.txt").read_text().splitlines():
        m = pat.match(ln.strip())
        if m:
            out.append({
                "ga": float(m.group(1)),
                "gb": float(m.group(2)),
                "klo": float(m.group(3)),
                "khi": float(m.group(4)),
                "steps": int(m.group(6)),
                "min_dk": float(m.group(8)),
                "min_slack": float(m.group(9)),
            })
    return out


def load_probe36():
    pat = re.compile(
        r"g=([0-9.]+)\s+k=\s*([0-9.]+)\s+N_exact=\s*(\d+)\s+B30=\s*(\d+)\s+B33=\s*(\d+)"
    )
    out = []
    for ln in (RES / "probe36_O0.txt").read_text().splitlines():
        m = pat.match(ln.strip())
        if m:
            out.append((float(m.group(1)), float(m.group(2)), int(m.group(3)), int(m.group(5))))
    return out


def load_ball_transfer():
    d = json.loads((RES / "ball_transfer_cert.json").read_text())
    return [(r["gamma_lo"], math.sqrt(r["lambda_covered_all_gamma_ge_gamma_lo"])) for r in d["rows"]]


def load_nearball_bands():
    d = json.loads((RES / "nearball_tail_cert.json").read_text())
    return [(r["g0"], r["g1"], r["R0"]) for r in d["rows"]]


def _add_region_rect(ax, x0, y0, w, h, color, alpha=FILL_ALPHA):
    ax.add_patch(Rectangle((x0, y0), w, h, facecolor=color, edgecolor="none", alpha=alpha, zorder=1))


def draw_region_map(ax, tail, nb_tail, zoom=False):
    k_min, k_max = 3.0, 2500.0
    g_min = 0.002

    # Thin pancake (0, 0.0055] (inside (0, 1/180])
    k_thin_seam = math.sqrt(79.0) * (0.0055 ** -0.75)
    _add_region_rect(ax, g_min, k_min, 0.0055 - g_min, k_thin_seam - k_min, GRAY)
    _add_region_rect(ax, g_min, k_thin_seam, 0.0055 - g_min, k_max - k_thin_seam, BLUE)

    # 28 unconditional lifted-Prufer tail bands [0.0055, 0.9700]
    for ga, gb, r0, _ in tail:
        w = gb - ga
        _add_region_rect(ax, ga, r0, w, k_max - r0, BLUE)
        if gb <= 0.1000 + 1e-9:
            _add_region_rect(ax, ga, k_min, w, r0 - k_min, TEAL)
        elif gb <= 0.9450 + 1e-9:
            _add_region_rect(ax, ga, k_min, w, 20.0 - k_min, GRAY)
            _add_region_rect(ax, ga, 20.0, w, r0 - 20.0, GREEN)
        else:
            # [0.9450, 0.9700]: ball transfer (0, 61.149] overlaps bridge [50, 420]
            _add_region_rect(ax, ga, k_min, w, 50.0 - k_min, ORANGE)
            _add_region_rect(ax, ga, 50.0, w, r0 - 50.0, GREEN)

    # Near-ball direct bands [0.97, 1.0]: ball transfer overlaps tail directly
    kcov_map = {0.97: 156.73, 0.98: 226.57, 0.99: 473.11, 0.995: 925.41}
    for ga, gb, r0 in nb_tail:
        kcov = kcov_map[round(ga, 4)]
        _add_region_rect(ax, ga, k_min, gb - ga, kcov - k_min, ORANGE)
        _add_region_rect(ax, ga, r0, gb - ga, k_max - r0, BLUE)

    # Crisp borders drawn on top of translucent fills
    ax.plot([0.0055, 0.0055], [k_min, k_max], color="#404040", lw=0.75, zorder=3)
    ax.plot([0.10, 0.10], [k_min, 320.0], color="#404040", lw=0.75, zorder=3)
    ax.plot([0.945, 0.945], [k_min, 420.0], color="#404040", lw=0.75, zorder=3)
    ax.plot([0.97, 0.97], [k_min, 420.0], color="#404040", lw=0.75, zorder=3)
    ax.plot([0.10, 0.945], [20.0, 20.0], color="#252525", lw=0.8, ls="--", zorder=3)
    ax.plot([0.945, 0.97], [50.0, 50.0], color="#a63603", lw=0.8, ls="--", zorder=3)
    if not zoom:
        ax.plot([0.10, 0.945], [140.0, 140.0], color="#00441b", lw=0.75, ls=":", zorder=3)
        ax.plot([0.10, 0.945], [320.0, 320.0], color="#00441b", lw=0.75, ls=":", zorder=3)

    # Tail step boundary curve on top
    xs_t, ys_t = [g_min, 0.0055], [k_thin_seam, k_thin_seam]
    for ga, gb, r0, _ in tail:
        xs_t.extend([ga, gb])
        ys_t.extend([r0, r0])
    for ga, gb, r0 in nb_tail:
        xs_t.extend([ga, gb])
        ys_t.extend([r0, r0])
    ax.plot(xs_t, ys_t, color="#08306b", lw=1.15, zorder=4)

    if zoom:
        ax.set_xlim(0.935, 1.0)
        ax.set_ylim(10.0, 2200.0)
        ax.set_yscale("log")
        ax.set_xticks([0.94, 0.96, 0.98, 1.0])
        ax.set_xticklabels(["0.94", "0.96", "0.98", "1.0"])
        ax.set_xlabel(r"near-ball $\gamma$")
        ax.set_title(r"(b) Near-ball zoom", fontsize=8.5, pad=4)
        ax.grid(True, which="major", ls=":", lw=0.4, alpha=0.45, zorder=0)
        return

    ax.set_xscale("log")
    ax.set_yscale("log")
    ax.set_xlim(g_min, 1.0)
    ax.set_ylim(k_min, k_max)
    ax.set_xlabel(r"axis ratio $\gamma = c/a$ (thin pancake $\to$ 4D ball)")
    ax.set_ylabel(r"spectral parameter $k = \sqrt{\lambda}$")
    ax.grid(True, which="major", ls=":", lw=0.4, alpha=0.45, zorder=0)


def region_legend_handles():
    return [
        Patch(facecolor=GRAY, edgecolor="#525252", alpha=FILL_ALPHA + 0.18, lw=0.7,
              label="low-frequency floor / initial interior (12 strips)"),
        Patch(facecolor=TEAL, edgecolor="#006666", alpha=FILL_ALPHA + 0.18, lw=0.7,
              label=r"low-$\gamma$ finite-$k$ cover (40 strips)"),
        Patch(facecolor=GREEN, edgecolor="#00441b", alpha=FILL_ALPHA + 0.18, lw=0.7,
              label="Carlson lifted-Prüfer bridge (891 strips)"),
        Patch(facecolor=BLUE, edgecolor="#08306b", alpha=FILL_ALPHA + 0.18, lw=0.7,
              label=r"all-$k$ tail (28 lifted-Prüfer + boundary tails)"),
        Patch(facecolor=ORANGE, edgecolor="#8c2d04", alpha=FILL_ALPHA + 0.18, lw=0.7,
              label="ball-transfer pillar (4D ball bound)"),
    ]


def make_fig1(tail, nb_tail):
    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(6.5, 3.85),
        gridspec_kw={"width_ratios": [2.7, 1.25], "wspace": 0.18},
    )
    draw_region_map(ax1, tail, nb_tail, zoom=False)
    ax1.set_title(r"(a) Complete cover on $(0, 1] \times (0, \infty)$", fontsize=8.5, pad=4)
    # Mark zoom box cleanly on panel (a)
    ax1.add_patch(Rectangle(
        (0.935, 10.0), 1.0 - 0.935, 2200.0 - 10.0,
        fill=False, edgecolor="#8c2d04", lw=0.85, ls="--", zorder=5,
    ))
    draw_region_map(ax2, tail, nb_tail, zoom=True)
    fig.legend(
        handles=region_legend_handles(),
        loc="upper center", bbox_to_anchor=(0.5, 0.995),
        ncol=2, frameon=True, framealpha=0.95, edgecolor="#bdbdbd",
        fontsize=7.2, columnspacing=1.1, handlelength=1.4,
    )
    fig.subplots_adjust(left=0.10, right=0.985, bottom=0.135, top=0.745, wspace=0.18)
    fig.savefig(ROOT / "figures" / "fig1_region_map.pdf")
    plt.close(fig)


def make_fig2(tail, nb_tail, bridge, bt):
    fig, (a1, a2) = plt.subplots(1, 2, figsize=(6.5, 3.0))

    # Left panel: 28 lifted-Prufer tail radii R_tail(gamma) + 4 near-ball tail steps + ball transfer k_cov
    xs, ys = [], []
    for ga, gb, r0, _ in tail:
        xs.extend([ga, gb])
        ys.extend([r0, r0])
    a1.plot(xs, ys, color="#08306b", lw=1.35, label=r"$R_{\rm tail}(\gamma)$ (28 bands)", zorder=3)
    a1.fill_between(xs, ys, 1020, color=BLUE, alpha=0.22, zorder=1)

    nb_xs, nb_ys = [], []
    for ga, gb, r0 in nb_tail:
        nb_xs.extend([ga, gb])
        nb_ys.extend([r0, r0])
    a1.plot(nb_xs, nb_ys, color="#08306b", lw=1.1, ls="--", label=r"near-ball tail $[0.97, 1]$", zorder=3)

    bt_sub = sorted([(g, kc) for g, kc in bt if g >= 0.85])
    a1.plot([p[0] for p in bt_sub], [p[1] for p in bt_sub],
            "o-", color=ORANGE, ms=2.8, lw=1.1, label=r"ball transfer $k_{\rm cov}(\gamma)$", zorder=4)
    a1.axhline(720, color="#525252", lw=0.65, ls=":", zorder=2)
    a1.text(
        0.04, 745, r"peak $R_{\rm tail} = 720$", fontsize=7.2, color="#252525",
        bbox=dict(boxstyle="round,pad=0.15", facecolor="white", edgecolor="none", alpha=0.85),
        zorder=5,
    )
    a1.set_xlim(0.0, 1.015)
    a1.set_ylim(0, 1020)
    a1.set_xlabel(r"axis ratio $\gamma$")
    a1.set_ylabel(r"spectral radius $k$")
    a1.set_title(r"(a) Certified all-$k$ tail threshold", fontsize=8.5)
    a1.grid(True, ls=":", lw=0.4, alpha=0.45, zorder=0)
    a1.legend(loc="lower center", frameon=True, framealpha=0.94, edgecolor="#bdbdbd", fontsize=6.7)

    # Right panel: min_slack / k^3 across all 891 bridge strips
    groups = [
        ("Band I: $k \\in [20, 140]$ (123)", [b for b in bridge if b["klo"] == 20], ORANGE, 4.5),
        ("Band II: $k \\in [140, 320]$ (265)", [b for b in bridge if b["klo"] == 140], TEAL, 3.2),
        ("Band III: $k \\in [320, R_{\\rm tail}]$ (493)", [b for b in bridge if b["klo"] == 320], BLUE, 2.2),
        ("Near-ball $[50, 420]$ (10)", [b for b in bridge if b["klo"] == 50], PURPLE, 7.0),
    ]
    for label, sub, col, ms in groups:
        gmid = [0.5 * (b["ga"] + b["gb"]) for b in sub]
        slk = [b["min_slack"] for b in sub]
        a2.scatter(gmid, slk, s=ms, color=col, alpha=0.65, label=label, edgecolors="none", zorder=3)
    a2.axhline(0.01501, color=RED, lw=0.85, ls="--", zorder=4)
    a2.text(
        0.54, 0.0025, r"global floor $+0.01501$", color=RED, fontsize=7.0,
        ha="center", va="bottom",
        bbox=dict(boxstyle="round,pad=0.12", facecolor="white", edgecolor="none", alpha=0.88),
        zorder=5,
    )
    a2.set_xlim(0.08, 0.99)
    a2.set_ylim(0.0, 0.185)
    a2.set_xlabel(r"strip midpoint $\gamma$")
    a2.set_ylabel(r"$\min\,(W_4 - B_{\rm cert}) / k^3$")
    a2.set_title("(b) Bridge safety margin (891 strips)", fontsize=8.5)
    a2.grid(True, ls=":", lw=0.4, alpha=0.45, zorder=0)
    a2.legend(loc="upper right", frameon=True, framealpha=0.94, edgecolor="#bdbdbd",
              fontsize=6.4, markerscale=1.35)

    fig.tight_layout(pad=0.8)
    fig.savefig(ROOT / "figures" / "fig2_tail_and_margins.pdf")
    plt.close(fig)


def make_fig3(probe):
    fig, (a1, a2) = plt.subplots(1, 2, figsize=(6.5, 2.85))
    gammas = sorted({p[0] for p in probe})
    p80 = [p for p in probe if p[1] == 80.0]
    gs = [p[0] for p in p80]
    w80 = (80.0 ** 4) / 64.0
    m_exact = [(w80 - p[2]) / (80.0 ** 3) for p in p80]
    m_cert = [(w80 - p[3]) / (80.0 ** 3) for p in p80]
    x = list(range(len(gs)))
    w = 0.36
    a1.bar([i - w / 2 for i in x], m_exact, width=w, color=BLUE, alpha=0.72,
           edgecolor="#08306b", lw=0.55, label=r"exact $(W_4 - N)/k^3$")
    a1.bar([i + w / 2 for i in x], m_cert, width=w, color=TEAL, alpha=0.72,
           edgecolor="#00441b", lw=0.55, label=r"certified $(W_4 - B_{\rm cert})/k^3$")
    a1.set_xticks(x)
    a1.set_xticklabels([f"{g:g}" for g in gs])
    a1.set_xlabel(r"axis ratio $\gamma$ (at $k = 80$)")
    a1.set_ylabel(r"normalized margin $/ k^3$")
    a1.set_title(r"(a) Exact vs certified margin at $k = 80$", fontsize=8.5)
    a1.grid(True, axis="y", ls=":", lw=0.4, alpha=0.45, zorder=0)
    a1.legend(loc="upper right", frameon=True, framealpha=0.94, edgecolor="#bdbdbd", fontsize=6.8)

    cols = ["#08306b", "#2171b5", "#238b45", "#d94801", "#a63603", "#6a51a3"]
    for g, col in zip(gammas, cols):
        pts = sorted([p for p in probe if p[0] == g], key=lambda t: t[1])
        ks = [p[1] for p in pts]
        mc = [((p[1] ** 4) / 64.0 - p[3]) / (p[1] ** 3) for p in pts]
        a2.plot(ks, mc, "o-", color=col, ms=3.2, lw=1.1, label=rf"$\gamma = {g:g}$")
    a2.axhline(0.0, color="#252525", lw=0.6, ls="--")
    a2.set_xlim(5, 85)
    a2.set_ylim(-0.01, 0.43)
    a2.set_xlabel(r"spectral parameter $k$")
    a2.set_ylabel(r"certified $(W_4 - B_{\rm cert}) / k^3$")
    a2.set_title("(b) 36-point cross-check (0 violations)", fontsize=8.5)
    a2.grid(True, ls=":", lw=0.4, alpha=0.45, zorder=0)
    a2.legend(loc="upper center", frameon=True, framealpha=0.94, edgecolor="#bdbdbd",
              fontsize=6.4, ncol=3, columnspacing=0.9)

    fig.tight_layout(pad=0.8)
    fig.savefig(ROOT / "figures" / "fig3_exact_spectrum_check.pdf")
    plt.close(fig)


def make_intro_shapes():
    fig, ax = plt.subplots(figsize=(6.0, 1.9))
    x = 0.0
    for g in (1.0, 0.6, 0.3, 0.12):
        a, c = g ** (-0.25), g ** 0.75
        x += a + 0.25
        ax.add_patch(Ellipse((x, 0), 2 * a, 2 * c, facecolor=BLUE, alpha=0.25, edgecolor="#08306b", lw=0.9))
        ax.text(x, -1.22, rf"$\gamma={g:g}$", ha="center", va="top", fontsize=8.5)
        x += a + 0.25
    ax.set_xlim(0, x)
    ax.set_ylim(-1.62, 1.15)
    ax.set_aspect("equal")
    ax.axis("off")
    fig.tight_layout(pad=0.3)
    fig.savefig(ROOT / "intro" / "figures" / "fig1_shapes.pdf")
    plt.close(fig)


def make_intro_pillars(tail, nb_tail):
    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(6.2, 3.65),
        gridspec_kw={"width_ratios": [2.7, 1.25], "wspace": 0.18},
    )
    draw_region_map(ax1, tail, nb_tail, zoom=False)
    ax1.set_title(r"(a) All shapes $(0, 1]$", fontsize=8.5, pad=4)
    ax1.add_patch(Rectangle(
        (0.935, 10.0), 1.0 - 0.935, 2200.0 - 10.0,
        fill=False, edgecolor="#8c2d04", lw=0.85, ls="--", zorder=5,
    ))
    draw_region_map(ax2, tail, nb_tail, zoom=True)
    fig.legend(
        handles=region_legend_handles(),
        loc="upper center", bbox_to_anchor=(0.5, 0.995),
        ncol=2, frameon=True, framealpha=0.95, edgecolor="#bdbdbd",
        fontsize=7.0, columnspacing=1.0, handlelength=1.35,
    )
    fig.subplots_adjust(left=0.105, right=0.985, bottom=0.14, top=0.735, wspace=0.18)
    fig.savefig(ROOT / "intro" / "figures" / "fig2_pillars.pdf")
    plt.close(fig)


def main():
    (ROOT / "figures").mkdir(exist_ok=True)
    (ROOT / "intro" / "figures").mkdir(parents=True, exist_ok=True)
    tail = load_tail_bands()
    nb_tail = load_nearball_bands()
    bridge = load_bridge_strips()
    probe = load_probe36()
    bt = load_ball_transfer()
    make_fig1(tail, nb_tail)
    make_fig2(tail, nb_tail, bridge, bt)
    make_fig3(probe)
    make_intro_shapes()
    make_intro_pillars(tail, nb_tail)
    print("Generated all 5 figures successfully.")


if __name__ == "__main__":
    main()
