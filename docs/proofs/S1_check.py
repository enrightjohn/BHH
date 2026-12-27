"""S1 numerical checks for the Steiner functional S(x) = inf_{m,y} MST(x ++ y).  numpy only; ~1-2 min.
Run:  python3 -I docs/proofs/S1_check.py
S is approximated from ABOVE (Weiszfeld descent on the MST adjacency, m = n-2 Steiner points, many
restarts).  Exact-lemma checks (A) use random Steiner sets and no optimisation.
Expected: every "(<=0)" row has max <= ~1e-9 (A: <= 1e-15), ratio row <= 1.
"""
import itertools, math, time
import numpy as np

rng = np.random.default_rng(2026)


def mst(P):
    N = len(P)
    if N <= 1:
        return 0.0, []
    D = np.sqrt(((P[:, None, :] - P[None, :, :]) ** 2).sum(-1))
    inT = np.zeros(N, bool); inT[0] = True
    best = D[0].copy(); par = np.zeros(N, int); tot = 0.0; edges = []
    for _ in range(N - 1):
        b = np.where(inT, np.inf, best); j = int(np.argmin(b))
        tot += b[j]; edges.append((par[j], j)); inT[j] = True
        upd = D[j] < best
        best = np.where(upd, D[j], best); par = np.where(upd, j, par)
    return tot, edges


def opt_tour(P):
    n = len(P)
    if n <= 1:
        return 0.0
    if n == 2:
        return 2 * float(np.linalg.norm(P[0] - P[1]))
    D = np.sqrt(((P[:, None, :] - P[None, :, :]) ** 2).sum(-1)); best = 1e18
    for perm in itertools.permutations(range(1, n)):
        if perm[0] > perm[-1]:
            continue
        t = D[0, perm[0]] + D[perm[-1], 0] + sum(D[perm[i], perm[i + 1]] for i in range(n - 2))
        best = min(best, t)
    return best


def S_heur(x, restarts=150, iters=400):
    n = len(x)
    if n <= 1:
        return 0.0
    m = max(n - 2, 0); best = mst(x)[0]
    if m == 0:
        return best
    lo, hi = x.min(0), x.max(0)
    for r in range(restarts):
        if r % 2 == 0:
            y = lo + (hi - lo) * rng.random((m, 2))
        else:
            y = np.array([x[rng.choice(n, 3, replace=n < 3)].mean(0) + 0.05 * rng.standard_normal(2)
                          for _ in range(m)])
        prev = 1e18
        for _ in range(iters):
            P = np.vstack([x, y]); w, edges = mst(P)
            best = min(best, w)
            if prev - w < 1e-12:
                break
            prev = w
            nb = [[] for _ in range(n + m)]
            for a, b in edges:
                nb[a].append(b); nb[b].append(a)
            for s in range(m):
                if not nb[n + s]:
                    continue
                Q = P[nb[n + s]]; d = np.linalg.norm(Q - P[n + s], axis=1)
                if (d < 1e-12).any():
                    continue
                wt = 1.0 / d; P[n + s] = (Q * wt[:, None]).sum(0) / wt.sum()
            y = P[n:]
    return best


res = {}
def rec(k, v): res.setdefault(k, []).append(v)
t0 = time.time()

print("sanity: unit square", S_heur(np.array([[0, 0], [1, 0], [1, 1], [0, 1]], float)), "vs", 1 + math.sqrt(3))
tri = np.array([[0, 0], [1, 0], [0.5, math.sqrt(3) / 2]]); c = tri.mean(0)
print("tri / tri+centre: MST %.4f -> %.4f (not monotone);  S %.4f -> %.4f (monotone)" %
      (mst(tri)[0], mst(np.vstack([tri, c]))[0], S_heur(tri), S_heur(np.vstack([tri, c]))))

# (A) exact lemmas, random Steiner sets
for _ in range(3000):
    n = rng.integers(1, 8); m = rng.integers(0, 5)
    x = rng.random((n, 2)); y = rng.random((m, 2)); z = rng.random(2); w = np.vstack([x, y])
    rec("A1 MST(w,z)-MST(w)-d(z;w)", mst(np.vstack([w, z]))[0] - mst(w)[0] - np.linalg.norm(w - z, axis=1).min())
    A = rng.random((rng.integers(1, 6), 2)); B = rng.random((rng.integers(1, 6), 2))
    ia, ib = rng.integers(len(A)), rng.integers(len(B))
    rec("A2 MST(A++B)-MST(A)-MST(B)-|a-b|", mst(np.vstack([A, B]))[0] - mst(A)[0] - mst(B)[0] - np.linalg.norm(A[ia] - B[ib]))
    lam = rng.uniform(0.1, 5); v = rng.standard_normal(2)
    rec("A3 |MST(lam w+v)-lam MST(w)|", abs(mst(lam * w + v)[0] - lam * mst(w)[0]))

# (B) S vs MST, OPT, G1, G2', Lipschitz
retries = 0
for n in [3, 4, 5, 6]:
    for _ in range(10 if n < 6 else 5):
        x = rng.random((n, 2)); Sx = S_heur(x); M = mst(x)[0]; O = opt_tour(x)
        rec("B1 S-MST", Sx - M)
        rec("B2 OPT/2-S", O / 2 - Sx)
        rec("B3 (sqrt3/2)MST-S  [Gilbert-Pollak]", math.sqrt(3) / 2 * M - Sx)
        for j in range(n):
            xm = np.delete(x, j, 0); Sm = S_heur(xm); dj = np.linalg.norm(xm - x[j], axis=1).min()
            if Sm > Sx or Sx > Sm + dj + 1e-9:   # heuristic is an upper bound: retry harder before judging
                retries += 1
                Sx = min(Sx, S_heur(x, 1000, 600)); Sm = min(Sm, S_heur(xm, 1000, 600))
            rec("B4 G1: S(x-j)-S(x)", Sm - Sx)
            rec("B5 G2': S(x)-S(x-j)-d_j", Sx - Sm - dj)
            rec("B6 ratio (S(x)-S(x-j))/d_j  (<=1)", (Sx - Sm) / dj)
        x2 = x + 0.1 * rng.standard_normal(x.shape)
        rec("B7 Lipschitz |S(x)-S(x')|-sum|x_i-x_i'|", abs(Sx - S_heur(x2)) - np.linalg.norm(x - x2, axis=1).sum())
    print("B n=%d done  %.0fs" % (n, time.time() - t0), flush=True)

# (C) merge for S and cell inequality (snake order, no factor 2)
for na, nb in [(2, 2), (3, 2), (3, 3), (4, 2)]:
    for _ in range(5):
        A = rng.random((na, 2)); B = rng.random((nb, 2)) + np.array([rng.uniform(0, 1.5), 0])
        d = min(np.linalg.norm(a - b) for a in A for b in B)
        rec("C1 merge: S(A++B)-S(A)-S(B)-min|a-b|", S_heur(np.vstack([A, B])) - S_heur(A) - S_heur(B) - d)


def cell_test(n, m):
    x = rng.random((n, 2))
    cx = np.minimum((x[:, 0] * m).astype(int), m - 1); cy = np.minimum((x[:, 1] * m).astype(int), m - 1)
    cells = {}
    for i in range(n):
        cells.setdefault((cx[i], cy[i]), []).append(i)
    snake = lambda c: c[0] * m + (c[1] if c[0] % 2 == 0 else m - 1 - c[1])
    keys = sorted(cells, key=snake)
    sub = sum(S_heur(x[cells[k]], 60, 200) for k in keys)
    reps = [x[cells[k][0]] for k in keys]
    link = sum(np.linalg.norm(reps[i] - reps[i + 1]) for i in range(len(reps) - 1))
    return S_heur(x, 60, 200), sub, link


for n, m in [(6, 2), (7, 2), (8, 3), (8, 2), (9, 3), (7, 3)]:
    for _ in range(4):
        Sx, sub, link = cell_test(n, m)
        rec("C2 cell: S(x)-sum S(x^j)-snake link", Sx - sub - link)
        rec("C3 cell: S(x)-sum S(x^j)-(1+sqrt2)m", Sx - sub - (1 + math.sqrt(2)) * m)

print()
for k, v in res.items():
    v = np.array(v); print("%-46s N=%5d  max=%+.3e  min=%+.3e" % (k, len(v), v.max(), v.min()))
print("optimiser retries needed in B4/B5:", retries)
print("total %.0fs" % (time.time() - t0))
