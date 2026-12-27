# M2: Nearest-neighbor tour bounds (paper proofs + Lean plan)

Sources: Rosenkrantz-Stearns-Lewis 1977 (RSL, SIAM J. Comput. 6:563-581) for the bound (paywalled; proof below is
my own re-derivation, checked numerically); Pritchard, arXiv cs/0702114, Sec. 2.2 + App. A (free) for the lower-bound family.
All statements below are for ANY tie-breaking and ANY start vertex.

## 1. Statements

**Setting.** V finite, |V| = n >= 1, `d : V -> V -> R` with d(x,x)=0, d>=0, d symmetric, triangle inequality
(a pseudometric; `[PseudoMetricSpace V]` is enough, zero distances between distinct points are allowed).
A *tour* is a bijection t : Fin n ≃ V; len(t) = sum_{i<n} d(t i, t (i+1 mod n)); OPT = min_t len(t) (n=1: len = 0).

**NN order.** c : Fin n ≃ V (c_0 = start, 0-indexed) is a *nearest-neighbor order* if
`NN(c) :  for all i < j < n :  d(c_i, c_{i+1}) <= d(c_i, c_j)` (so i+1 <= n-1 is automatic).
This holds for every tie-breaking rule. Its length is NNlen(c) = sum_{i<n-1} d(c_i,c_{i+1}) + d(c_{n-1}, c_0) (path plus closing edge).
Existence for every start s: greedy recursion, T0 below.

**T1 (RSL upper bound).** If NN(c) then for every tour t: NNlen(c) <= (1/2)(ceil(log2 n) + 1) * len(t); hence <= ... * OPT.
Lean: `nn_tour_le (d) (hd...) (c : Fin n ≃ V) (hc : IsNN d c) (t : Fin n ≃ V) : nnLen d c ≤ ((Nat.clog 2 n + 1 : ℝ) / 2) * tourLen d t`.
Valid for all n >= 1 (n=1: both sides 0; n=2: ratio 1).

**T1' (path version, by-product).** sum_{i<n-1} d(c_i,c_{i+1}) <= (1/2) ceil(log2 n) * len(t).

**T0 (existence).** For every s in V there is c with c_0 = s and NN(c) (greedy: pick any minimizer over the remaining set).

**T2 (log lower bound, optional).** Layered-ring metrics LR_k(2^m) (defined in 2.8): n = |V|, a Hamiltonian cycle of unit edges so
OPT = n, and a valid NN order of length (k+1)(2^m+1) (path (k+1)(2^m+1)-1 plus closing edge 1). Consequences:
(a) for every C there is a finite metric and NN order with NNlen >= C*OPT (fixed k, m -> infinity: ratio -> k+1) [easy];
(b) with k = floor(m/4): ratio >= (1/4 - o(1)) log2 n; with k=m/(2+δ): (1/2-o(1)) log2 n (Pritchard Thm 2.9, needs Chernoff) [stretch].
Together with T1 this shows Θ(log n); constants RSL: upper (1/2)log2 n, so the leading constant 1/2 is tight (Pritchard).

## 2. Proofs

Notation: write ℓ_i = d(c_i,c_{i+1}) for 0 <= i <= n-2; OPT-bound is for an arbitrary tour t, call L = len(t).
Index set I = {0..n-2}.

**2.1 L1 (two-point bound).** For x,y in V (n>=2): L >= 2 d(x,y). Proof: the tour splits into two arcs x->y and y->x; each has length >= d(x,y) by the triangle inequality.

**2.2 L2 (shortcut).** Let l be a cyclic list (Nodup) of the tour t and l' a sublist. Then cyc(l') <= cyc(l), where cyc(l) = sum of d over cyclically consecutive entries (cyc of [] and [a] is 0, cyc [a,b] = 2d(a,b)).
Proof: delete one entry at a time; deleting x between p and q replaces d(p,x)+d(x,q) by d(p,q) <= it. Induct on the number of deleted entries. (Cyclic rotation invariance lets x be assumed non-head.)

**2.3 L3 (charging, pure combinatorics).** Let m >= 2, u_0..u_{m-1} distinct naturals (a cycle), w : N -> R with w >= 0 on them, and E = sum_{j<m} w(min(u_j, u_{j+1 mod m})).
Let M = max u_j. Let Small ⊆ {u_j} \ {M}, θ >= 0 with w(a) <= θ for a in Small, and w(b) >= θ for b in {u_j} \ Small \ {M}. Then
`E >= 2 * sum_{a in Small} w(a) + θ*(m - 2|Small|)` provided 2|Small| <= m.
Proof. Let μ_v = #{j : min(u_j,u_{j+1}) = v}. (i) μ_v <= 2: such j satisfies u_j = v or u_{j+1} = v, i.e. j ∈ {pos(v), pos(v)-1}. (ii) μ_M = 0 because the two endpoints of each edge are distinct (m>=2, Nodup) so the min is not the max. (iii) sum_v μ_v = m (one min per edge). Then E = sum_v μ_v w(v) and
E - 2 sum_Small w - θ(m - 2|Small|) = sum_{v∈Small} (μ_v - 2)(w_v - θ) + sum_{v∉Small, v≠M} μ_v (w_v - θ) >= 0,
as every summand is a product of two nonpositive or two nonnegative numbers (for v=M, μ=0 contributes 0). ∎

**2.4 L4 (key lemma K).** Assume NN(c), tour t, S ⊆ I with |S| = k >= 1, and Small ⊆ S with |Small| = ceil(k/2) such that ℓ_a <= ℓ_b for all a∈Small, b∈S\Small. Then
`sum_{a∈Small} ℓ_a <= L/2`.
Proof. Let S' = {c_i : i∈S} ∪ {c_{n-1}} (k+1 points, k+1 >= 2) and l' the sublist of the tour t restricted to S'; by L2, cyc(l') <= L.
Write l' as a cycle of *indices* u_j (u = c^{-1} of entries), m = k+1, max = n-1 (c_{n-1} is in S', and n-1 ∉ S).
For indices a<b (b <= n-1), d(c_a,c_b) >= d(c_a,c_{a+1}) = ℓ_a by NN(c) (here a <= n-2). By symmetry of d, each edge (u_j,u_{j+1}) has length >= ℓ_{min(u_j,u_{j+1})}.
So L >= cyc(l') >= E with w = ℓ. Apply L3 with Small, θ = max_{Small} ℓ (Small nonempty), m = k+1 and 2|Small| = 2 ceil(k/2) <= k+1:
L >= 2 sum_Small ℓ + θ(k+1-2ceil(k/2)) >= 2 sum_Small ℓ. ∎
(k=1 gives ℓ_a <= L/2.)

**2.5 L5 (halving induction).** For all j >= 0 and every A ⊆ I with |A| < 2^j: sum_{a∈A} ℓ_a <= j * L/2.
Proof, induction on j. j=0: A=∅. Step: |A| = k < 2^{j+1}; k=0 trivial. Split A = Small ⊔ Big, Small the ceil(k/2) elements of A with smallest ℓ (exists by repeatedly removing a minimizer), Big the other floor(k/2) < 2^j elements. L4 gives sum_Small ℓ <= L/2; IH gives sum_Big ℓ <= jL/2. ∎

**2.6 Proof of T1/T1'.** n=1: trivial. n>=2: A = I has |A| = n-1 < n <= 2^{clog2 n} (Nat.le_pow_clog) so L5 gives sum_{i<n-1} ℓ_i <= clog2(n) * L/2 (T1'). The closing edge d(c_{n-1},c_0) <= L/2 by L1. Add. ∎
(Why this beats the naive count: adding c_{n-1} to S in L4 lets the cycle spend the extra edge, giving ceil(k/2) instead of floor(k/2); the naive version only yields ceil(log2(n-1))+2.)

**2.7 Proof of T0.** Induct on |R|: from the current vertex x with remaining R ≠ ∅ choose y∈R minimizing d(x,·) (`Finset.exists_min_image`); then NN holds because every later element is in R at that time.

**2.8 Tightness family (T2).** Fix m>=1, k>=1, N=2^m. Positions are Z/(N+1). Layers (naturals in [0,N]): L_1 = {0,1,2,4,...,2^m}; for i>=1,
L_{i+1} = {0} ∪ ⋃_{a<b consecutive in L_i} {a + 2^t : 0 <= t <= log2(b-a)}.
Facts (induction): L_i ⊆ L_{i+1} (NOTE: Pritchard's text writes the reverse inclusion, a typo); consecutive elements of every L_i differ by a power of 2; |L_i| <= (m+2)^i.
V = backbone {(0,p) : 0<=p<=N} ∪ {(i,p) : 1<=i<=k, p∈L_i}. Metric d(u,v) = 0 if u=v, else max(1, ring distance of positions, ring distance = min(|p-q|, N+1-|p-q|)).
It is a metric (ring distance is one, and for distinct u,v,w: d(u,w) <= max(1,rd(u,w)) <= d(u,v)+d(v,w) since both terms >= 1).
- OPT = n: the cycle b_0 ... b_N, ... visits all nodes of position 0, then position 1, etc., using edges of length 1 (positions differ by <=1 mod N+1, same-position nodes are at distance 1), and every tour edge has length >= 1.
- NN order: backbone in increasing position, then layer k, k-1, ..., 1, each in increasing position. Cost of path: backbone N, each layer N, k+1 stages joined by k unit steps: (k+1)N + k = (k+1)(N+1) - 1; closing edge position N -> 0 costs 1. Total (k+1)(N+1).
- Validity (each step goes to a nearest unvisited node). Steps of length 1 (backbone, between stages, or b=a+1) are trivially nearest since distinct points are >=1 apart. Remaining step: ℓ^i_a -> ℓ^i_b with a<b consecutive in L_i, b-a = 2^s >= 2, a >= 1.
 Unvisited nodes: layer-i nodes with position p >= b, and all nodes of layers j<i, whose positions lie in L_j ⊆ L_{i-1}.
 Claim A: b <= 2a, so b-a <= a. (a = a'+2^t for a leg (a',b') of L_{i-1} (for i=1: legs of {0,1,2,4,..}, b=2a); since b-a>=2 and consecutive, a is interior to the leg, b = a+2^t = 2a - a' <= 2a.)
 Claim B: L_{i-1} ∩ (2a-b, b) = ∅. (2a-b = a' ∈ L_{i-1}, b = a'+2^{t+1} <= b', and L_{i-1} has no point strictly inside the leg (a',b').)
 Distance to layer-i node at p >= b: p-a >= b-a, and the wrap-around way is N+1-(p-a) >= a+1 > b-a. To a lower-layer node at p ∉ (2a-b,b): if p >= b same as before; if p <= 2a-b = a-(b-a): a-p >= b-a and wrap N+1-(a-p) >= N+1-a >= b-a since b<=N. So all unvisited nodes are >= b-a away. ∎ (Checked by program for m<=8, k<=4.)
- Count: |V| <= (N+1) + sum_{i<=k} (m+2)^i <= N+1 + k(m+2)^k. For fixed k, ratio >= (k+1)(N+1)/(N+1+k(m+2)^k) -> k+1 (T2a). Exact count (Pritchard App. A): n = 2^m + k + 1 + 2k + sum_{i=1}^k (2k-2i+1) C(m-1,i) (checked numerically); with k=floor(m/4), sum_{i<=k} C(m-1,i) <= 2^{0.82 m}, so n = 2^m(1+o(1)), ratio ≥ (k+1)(1-o(1)) = (1/4-o(1)) log2 n (T2b).

## 3. Numerical verification (Python, /tmp/m2_scripts)

- Exhaustive-over-ties NN (all starts, all tie-breaks) vs exact OPT: random shortest-path metrics n=2..8, hill-climbing adversary n=4..10. Max ratios found: n=4: 1.333, 5: 1.5, 6: 1.576, 7: 1.632, 8: 1.75, 9: 1.857, 10: 1.833. RSL bounds: 1.5, 2, 2, 2, 2, 2.5, 2.5. Never violated; the gap suggests the leading constant is only reached for much larger n.
- Lemma K (all subsets S of I, ceil(k/2) smallest ℓ vs OPT/2): max ratio exactly 1.0 for n<=6 on random instances (tight), never above.
- Lines (n<=32) hill-climbed: ratio plateaus at 1.5, so a line does not witness log growth. Tree metrics n<=20: <=1.62.
- Layered rings: NN validity of the stated order, the node-count formula and the path cost (k+1)(2^m+1)-1 verified for m=3..8, k=1..4. Best ratios from the formula: m=16: 5.19 (k=5); m=32: 10.96; m=64: 23.54 (RSL upper at those n: 9, 17, 33).

## 4. Lean plan

Files: `BHHLean/NN/Basic.lean` (defs), `Shortcut.lean` (L1,L2), `Charge.lean` (L3), `Main.lean` (L4,L5,T1,T0), `LayeredRing.lean` (T2, optional).
Defs: `cycLen (d) (l : List V) : ℝ := ((l.zip (l.rotate 1)).map fun p => d p.1 p.2).sum`; `tourLen d (t : Fin n ≃ V) := cycLen d (List.ofFn t)`;
`IsNN d (c : Fin n ≃ V) : Prop := ∀ i j : ℕ, (hi : i < j) (hj : j < n), d (c ⟨i,_⟩) (c ⟨i+1,_⟩) ≤ d (c ⟨i,_⟩) (c ⟨j,_⟩)`;
`nnLen`. Better to work with `c : ℕ → V` plus `n` for the arithmetic and convert once.

| Lemma | Statement sketch | Mathlib / reuse | Size |
|---|---|---|---|
| `cycLen_sublist_le` | `l₁ <+ l₂ → cycLen d l₁ ≤ cycLen d l₂` (d pseudometric) | `List.Sublist`, `List.rotate`; port O'Keefe `cycleLen_sublist_le` (MIT, ℝ×ℝ version, TourHelpers.lean:163), or Mahdi Shortcut.lean (Apache) | 80-150 |
| `two_mul_dist_le_tourLen` | `x ≠ y∈V → 2 d x y ≤ tourLen d t` | via sublist [x,y] and cycLen [x,y] = 2d | 30 |
| `cycle_charge` (L3) | as 2.3 on `List ℕ` Nodup, `w : ℕ → ℝ`, `Finset ℕ` Small | `Finset.sum_comm`, fiber counting `Finset.card_le_card_of_injOn`, `Finset.sum_le_sum`; μ_v ≤ 2 via `{pos v, pos v - 1}` | 120-200 |
| `exists_lowest_subset` | `∀ S : Finset ι, q ≤ #S → ∃ L ⊆ S, #L = q ∧ ∀ a∈L, ∀ b∈S\L, w a ≤ w b` | induct on q with `Finset.exists_min_image` (not `exists_subset_card_eq`, which has no order) | 30 |
| `key_K` (L4) | as 2.4 | `List.filter` of tour list, `List.map c.symm`, L2, L3 | 100-150 |
| `sum_le_halving` (L5) | `∀ j A, #A < 2^j → ∑ ℓ ≤ j*L/2` | induction on j | 40 |
| `nn_tour_le` (T1) | as T1 | `Nat.le_pow_clog`, `Nat.clog` | 40 |
| `exists_nnOrder` (T0) | `∀ s, ∃ c, c 0 = s ∧ IsNN d c` | `Finset.exists_min_image`, induction on card | 60-100 |
| `LayeredRing` (T2a) | metric instance, NN order valid, OPT = n, fixed-k ratio → k+1 | `Nat.log`, `Finset`, `Fin`-free design on `(ℕ × ℕ)` subtype | 400-600 |
| T2b | asymptotic (1/4) log n | `Nat.choose` bounds | +200, optional |

Total core (T1+T0): about 500-800 lines. T2: 400-800, lower priority.
Dependence: nothing here is needed for BHH existence; M2 is a standalone result and a good first pipeline test (no measure theory).

## 5. Pitfalls

1. Pseudometric: d(x,y)=0 for x≠y allowed; nothing divides by distances. Do not assume `dist` injective.
2. Symmetry is used (edges of the shortcut cycle are traversed in either direction).
3. Closing edge: NN's last step c_{n-1}→c_0 is NOT a nearest-neighbor choice; bounded separately by L1. The L4 trick of adding c_{n-1} to S' is what yields `ceil(k/2)`; without it the bound is off by one.
4. The NN property only constrains j>i: never claim d(c_i,c_{i+1}) <= d(c_j,c_i) for j<i. Index off-by-one: ℓ_i defined only for i <= n-2; S ⊆ {0..n-2}.
5. Ties: IsNN is a ≤-predicate, so the theorem covers all tie-breaking. A strict `argmin`-defined function needs T0 only to show non-vacuity.
6. n=1, n=2: `cycLen [a] = 0`, `cycLen [a,b] = 2d` (rotation of a 2-list repeats the edge). Cycle with 2 vertices has μ_v=2 for the min vertex: L3 handles it (needs `Nodup`, not `length ≥ 3`).
7. `Fin n` successor wraps; prefer ℕ-indexed `c` with explicit `i+1 < n`. Real `Nat.clog 2 n` cast; do not use `Real.logb`.
8. Pritchard's printed `L_{i+1} ⊆ L_i` is a typo (true inclusion is L_i ⊆ L_{i+1}); his proof otherwise needs Claims A/B above (his text compresses them).
9. Pritchard's own upper-bound theorem (ln n, integer costs, path) is weaker than RSL: do NOT formalize it as "RSL". T1 above is the RSL constant with a full proof.
10. `ℝ×ℝ` has the sup metric in Mathlib; M2 is generic over a pseudometric so unaffected, but if instantiated on the plane use `EuclideanSpace ℝ (Fin 2)`.
11. T2b's asymptotics (entropy bound) are the only non-elementary step; T2a avoids them via the crude `|L_i| ≤ (m+2)^i`.
