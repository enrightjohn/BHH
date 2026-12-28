"""Figures for the BHH explainer.  Tours are found with nearest-neighbour + 2-opt, so each tour length is
an UPPER estimate of the true shortest tour L_n (slightly high).  Run: python3 -I make_figures.py"""
import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.animation import FuncAnimation, PillowWriter

rng = np.random.default_rng(1)
LO, HI = 5/8, 0.946          # proved bounds on beta (README: BetaHat.bhh_bounds_hat)

def tour_len(P, t): return np.linalg.norm(P[t] - P[np.roll(t, -1)], axis=1).sum()

def solve(P):
    n = len(P); D = np.linalg.norm(P[:, None] - P[None], axis=2)
    t = [0]; left = set(range(1, n))
    while left:
        j = min(left, key=lambda k: D[t[-1], k]); t.append(j); left.remove(j)
    t = np.array(t); improved = True
    while improved:                       # 2-opt
        improved = False
        for i in range(n - 2):
            a, b = t[i], t[i + 1]
            c = t[i + 2:]; d = np.roll(t, -1)[i + 2:]
            delta = D[a, c] + D[b, d] - D[a, b] - D[c, d]
            if i == 0: delta[-1] = 0
            k = int(np.argmin(delta))
            if delta[k] < -1e-12:
                j = i + 2 + k; t[i + 1:j + 1] = t[i + 1:j + 1][::-1]; improved = True
    return t

def sample(n): P = rng.random((n, 2)); return P, tour_len(P, solve(P))

# Fig 1: one instance
P = rng.random((80, 2)); t = solve(P); tt = np.append(t, t[0])
fig, ax = plt.subplots(figsize=(4.8, 4.8))
ax.plot(P[tt, 0], P[tt, 1], "-", color="#2b8cbe", lw=1.4); ax.plot(P[:, 0], P[:, 1], "o", color="k", ms=3.5)
ax.set_aspect("equal"); ax.set_xticks([]); ax.set_yticks([])
ax.set_title(f"n = 80 random points, short tour\nlength {tour_len(P,t):.2f},  length/√n = {tour_len(P,t)/np.sqrt(80):.2f}", fontsize=10)
fig.tight_layout(); fig.savefig("tour_example.png", dpi=160); plt.close(fig)

# Fig 2: mean length/√n converges inside the proved bracket; spread of L_n stays bounded
ns = [10, 20, 40, 80, 160, 320]; R = 30
res = {n: np.array([sample(n)[1] for _ in range(R)]) for n in ns}
fig, (a, b) = plt.subplots(1, 2, figsize=(9.6, 4))
a.axhspan(LO, HI, color="#fdd49e", alpha=.6, label=f"proved: {LO:.3f} ≤ β ≤ {HI}")
m = [res[n].mean() / np.sqrt(n) for n in ns]; s = [res[n].std() / np.sqrt(n) for n in ns]
a.errorbar(ns, m, yerr=s, fmt="o-", color="#08519c", capsize=3, label="simulated mean ± sd of L_n/√n")
a.set_xscale("log"); a.set_ylim(.4, 1.2); a.set_xlabel("n points"); a.set_ylabel("tour length / √n"); a.legend(frameon=False, fontsize=8)
a.set_title("L_n/√n settles to a constant β", fontsize=10)
b.plot(ns, [res[n].std() for n in ns], "o-", color="#08519c"); b.set_xscale("log"); b.set_ylim(0, .6)
b.set_xlabel("n points"); b.set_ylabel("sd of L_n (not divided by √n)"); b.set_title("…and L_n itself barely fluctuates", fontsize=10)
fig.tight_layout(); fig.savefig("convergence.png", dpi=160); plt.close(fig)

# Animation: grow n; show tour and running L_n/√n against the proved bracket
frames = [10, 14, 20, 28, 40, 56, 80, 112, 160, 224, 320]; hist = []
fig, (a1, a2) = plt.subplots(1, 2, figsize=(9.6, 4.4))
def draw(k):
    n = frames[k]; P = rng.random((n, 2)); t = solve(P); L = tour_len(P, t); hist.append((n, L / np.sqrt(n)))
    a1.clear(); a2.clear(); tt = np.append(t, t[0])
    a1.plot(P[tt, 0], P[tt, 1], "-", color="#2b8cbe", lw=1); a1.plot(P[:, 0], P[:, 1], "o", color="k", ms=2.5)
    a1.set_aspect("equal"); a1.set_xticks([]); a1.set_yticks([]); a1.set_title(f"n = {n}, length/√n = {L/np.sqrt(n):.2f}", fontsize=10)
    a2.axhspan(LO, HI, color="#fdd49e", alpha=.6, label="proved range for β")
    a2.plot(*zip(*hist), "o-", color="#08519c"); a2.set_xscale("log"); a2.set_xlim(8, 400); a2.set_ylim(.4, 1.6)
    a2.set_xlabel("n points"); a2.set_ylabel("tour length / √n"); a2.legend(frameon=False, loc="upper right")
    a2.set_title("one random instance per n", fontsize=10); fig.tight_layout()
FuncAnimation(fig, draw, frames=len(frames), repeat=False).save("tours_grow.gif", writer=PillowWriter(fps=1.5))
