"""Plot the two measured sextic projections from the original cylinder's checked event ledger."""

import argparse
import json
import subprocess
from math import log, sqrt
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D

HERE = Path(__file__).resolve().parent
FIGURES = HERE.parents[3] / "docs/figures"
INK = "#172d42"
BLUE = "#00748b"
GOLD = "#aa490a"
GRAY = "#617487"


def event_boundary(ax, polygon):
    events = polygon["events"]
    for event, following in zip(events, events[1:]):
        left, right = event["left"]["xy"], event["right"]["xy"]
        x, y = zip(right, following["left"]["xy"])
        ax.plot(x, y, color=BLUE, lw=1.6, zorder=2)
        if left == right:
            continue
        color = GOLD if event["x"] == 829 else INK
        ax.annotate("", right, left,
                    arrowprops={"arrowstyle": "-|>", "color": color, "lw": 2,
                                "shrinkA": 0, "shrinkB": 0, "mutation_scale": 11})
        ax.plot(*left, "o", ms=3.5, color=color)
        if event["x"] == 829:
            ax.text((left[0]+right[0])/2, left[1]-.036, "829 jump", color=GOLD,
                    fontweight="semibold", ha="center", va="top")
    first, last = events[0]["left"]["xy"], events[-1]["left"]["xy"]
    ax.plot(*zip(last, first), ls="--", color=GRAY, lw=1.4, zorder=1)
    ax.scatter(*first, s=32, facecolor="white", edgecolor=INK, zorder=4)
    ax.annotate("821", first, xytext=(3, 8), textcoords="offset points", ha="center")
    ax.scatter(*last, s=24, color=INK, zorder=4)
    ax.annotate("853", last, xytext=(-4, 9), textcoords="offset points", ha="right")
    ax.set(xlim=(-.17, .73), ylim=(-.94, -.31), aspect="equal",
           xlabel=r"$X=S/\sqrt{x}$", ylabel=r"$Y=\sqrt{3}\,D/\sqrt{x}$")
    ax.legend(handles=[Line2D([], [], color=GRAY, linestyle="--", label="Closing chord")],
              loc="upper left", frameon=False, handlelength=2.2)


def score_rail(ax, polygon):
    events = polygon["events"]
    start = events[0]["x"]
    for event, following in zip(events, events[1:]):
        a, b = event["x"], following["x"]
        xx = [a+(b-a)*i/40 for i in range(41)]
        uu = [log(x/start) for x in xx]
        height = [event["right"]["S"]/sqrt(x) for x in xx]
        color = BLUE if height[0] >= 0 else GOLD
        ax.fill_between(uu, height, 0, color=color, alpha=.22)
        ax.plot(uu, height, lw=2, color=color)
        ax.plot([uu[0]]*2, [event["left"]["xy"][0], height[0]], color=INK, lw=1.2)
    ax.axhline(0, lw=.8, color=INK)
    ax.axvline(log(829/start), lw=.85, ls=":", color=GRAY)
    ax.set(xticks=[log(x/start) for x in [821,829,837,845,853]],
           xticklabels=["821","829","837","845","853"], ylim=(-.16,.70),
           xlabel="Prime cutoff  x  (logarithmic axis)", ylabel=r"Signed reading  $S/\sqrt{x}$")
    ax.text(.55, .83, f"Gain    {polygon['masses']['above']:.8f}",
            color=BLUE, transform=ax.transAxes, fontweight="semibold")
    ax.text(.55, .73, f"Loss    {polygon['masses']['below']:.8f}",
            color=GOLD, transform=ax.transAxes, fontweight="semibold")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=FIGURES/"prime-cylinder-planimeter-829.png")
    args = parser.parse_args()
    receipt = json.loads(subprocess.check_output(["node", HERE/"check_green_planimeter.cjs", "--restricted"]))
    polygon = receipt["arithmetic821to853"]
    plt.rcParams.update({"font.size": 10, "text.color": INK, "axes.labelcolor": INK,
                         "xtick.color": INK, "ytick.color": INK, "axes.spines.right": False,
                         "axes.spines.top": False, "axes.edgecolor": "#a1aeb7",
                         "figure.facecolor": "white", "axes.facecolor": "white"})
    fig, (phase, rail) = plt.subplots(1, 2, figsize=(10.4, 4.7))
    fig.subplots_adjust(left=.085, right=.975, bottom=.21, top=.78, wspace=.32)
    fig.suptitle("One prime window, two area readings", x=.065, y=.97, ha="left",
                 fontsize=20, fontweight="bold")
    fig.text(.066, .867, "Original sextic cylinder  ·  displayed cycle labels  ·  cutoffs 821 to 853",
             color=GRAY, fontsize=11)
    phase.set_title("Event interaction", loc="left", fontsize=13, pad=10, fontweight="semibold")
    rail.set_title("Gain and loss on the log rail", loc="left", fontsize=13, pad=10, fontweight="semibold")
    event_boundary(phase, polygon)
    score_rail(rail, polygon)
    fig.text(.066, .045, "The left boundary includes the entry just after 821. The right boundary stops at 853, before its entry.",
             color=GRAY, fontsize=9)
    fig.savefig(args.output, dpi=165, facecolor="white")
    plt.close(fig)


if __name__ == "__main__":
    main()
