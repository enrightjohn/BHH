# M3: deterministic Euclidean geometry for TSP in the unit square

Status: paper proofs complete, constants checked numerically (`/tmp/m3_scripts/check.py`, `adv.py`; all assertions passed).
No Lean written. Conventions below match `BHHLean/Defs.lean` and the skeleton `BHHLean/Geometry.lean`.

## 0. Conventions

* Points `p : Fin n -> R^2` (indexed families, repeats allowed). `|.|` is Euclidean distance (`euclidDist`).
* `L(p) = min over sigma in Perm(Fin n) of sum_i |p(sigma i) - p(sigma(i+1))|` (`euclidTourLength`). `L=0` for `n<=1`, `L = 2|p0-p1|` for `n=2`.
* `Q = [0,1]^2`. `r_i(p) = min_{j != i} |p_i - p_j|` (`nnDist`), defined for `n>=2`.
* `p_{-i}` = family with index `i` deleted (`p o i.succAbove`).
* Facts used freely: `|a-b| <= |a_1-b_1| + |a_2-b_2|`; `|a-b| <= sqrt 2` on `Q`; `|a-b|_2 <= sqrt2 * |a-b|_inf`.

## 1. Statements (candidates to freeze)

| id | statement |
|----|-----------|
| G0 | (a) `L(p o e) = L(p)` for `e : Fin n ≃ Fin n`. (b) `L(lam*p + v) = |lam| L(p)` for `lam in R`, `v in R^2`. |
| G1 (removal) | For `f : Fin m ↪ Fin n`: `L(p o f) <= L(p)`. In particular `L(p_{-i}) <= L(p)`. |
| G2 (insertion) | `n>=2`, `i != j`: `L(p) <= L(p_{-i}) + 2|p_i - p_j|`. Hence `L(p) <= L(p_{-i}) + 2 r_i`. |
| G2' | `0 <= Delta_i := L(p) - L(p_{-i}) <= 2 r_i` for `n>=2`. |
| G3 (merge) | `A : Fin a -> R^2`, `B : Fin b -> R^2`, `i : Fin a`, `j : Fin b`: `L(A ⊔ B) <= L(A) + L(B) + 2|A_i - B_j|`. (`⊔` = disjoint union, i.e. `Fin (a+b)` append.) |
| G4 (strip) | All `p_i in Q`, any `n`: `L(p) <= 2 sqrt(n) + 7/2`. (Proof gives `2 sqrt n + 2 + sqrt 2`.) |
| G5 (cells) | `m>=1`, all `p_i in Q`, cells `Q_{ab} = [a/m,(a+1)/m] x [b/m,(b+1)/m]`, each point assigned to one cell containing it (floor, last cell closed): `L(p) <= sum_{cells c} L(p|_c) + 2(1+sqrt2) m`. |
| G5' (scaled) | Same for a square of side `s`: `L(p) <= sum_c L(p|_c) + 2(1+sqrt2) s m`; and `p_i in square of side s` gives `L(p) <= s(2 sqrt n + 7/2)`. |
| G6 (quasi-Lipschitz union) | `p, q` in `Q`: `0 <= L(p ⊔ q) - L(p) <= 2 sqrt(|q|) + 7/2 + 2 sqrt 2`. With `|q|=1`: `0 <= L_{n+1}-L_n <= 2 sqrt2` (`n>=1`). |
| G7 (packing) | `n>=2`, `p_i in Q`: `sum_i r_i^2 <= 8`. (Sharper: `4(1+sqrt2)^2/pi < 7.43` with disks. Observed sup: 4.) |
| G8 (Efron-Stein input) | `n>=2`, `p_i in Q`: `sum_i (L(p) - L(p_{-i}))^2 <= 32` (pointwise, deterministic). |

Consequence (needs Efron-Stein, not in M3): for i.i.d. points, `Var L_n <= sum_i E[(L_n - L_{n-1}^{(i)})^2] <= 32` for all `n`. The leave-one-out function `L(p_{-i})` does not depend on `X_i`, as the inequality requires.

Not claimed: Few's `sqrt(2n)+7/4`. The reverse of G5 (`sum_c L(p|_c) <= L(p) + C m`) is false in general (Section 4).

## 2. Proofs

### G0
(a) `cycleLength (p o e) sigma = cycleLength p (e o sigma)`; `Equiv.iInf_comp` (already `tourLength_comp_equiv`).
(b) `lam=0`: all points equal, both sides 0. `lam != 0`: `cycleLength (lam p + v) sigma = |lam| cycleLength p sigma` termwise; take inf.

### G1 (removal)
Take an optimal cyclic order of `p`. Delete the indices outside `range f` one at a time; each deletion replaces `a -> x -> b` by `a -> b` and `|a-b| <= |a-x| + |x-b|`. The surviving cyclic order is a tour of `p o f` (relabel by `f`). Sizes `<=2` are trivial.

### G2 (insertion)
`m := n-1 >= 1`. If `m=1`, `L(p_{-i})=0`, `L(p)=2|p_i-p_j|`: equality. Else take an optimal cyclic order of `p_{-i}` and let `z` be the successor of `p_j`. Replace the edge `p_j -> z` by `p_j -> p_i -> z`. New cost `= old - |p_j z| + |p_j p_i| + |p_i z| <= old + 2|p_i p_j|` because `|p_i z| <= |p_i p_j| + |p_j z|`. G2' = G1 + G2 with `j` a nearest index.

### G3 (merge)
Empty `A` or `B` is trivial. Take optimal cyclic orders `a=A_i, a_2, ..., a_s` and `b=B_j, b_2, ..., b_t` (rotate so each starts at the chosen point). Form the single cyclic order `a, a_2..a_s, b, b_2..b_t` (back to `a`). Cost `= L(A) - |a_s a| + |a_s b| + [L(B) - |b_t b|] + |b_t a|`. By the triangle inequality `|a_s b| <= |a_s a| + |a b|` and `|b_t a| <= |b_t b| + |b a|`. So cost `<= L(A) + L(B) + 2|ab|`. (For `s=1` or `t=1` the same identity holds with `a_s = a`.) No shortcutting step is needed.

### G4 (strip, boustrophedon)
`n>=1`, `k = ceil sqrt n`, so `sqrt n <= k < sqrt n + 1`, `w = 1/k`. Strip `t` (`t=1..k`) holds the points with `y in [(t-1)w, tw]`; assign by floor (top strip closed). Let the nonempty strips be `S_1..S_{k'}` (in increasing `t`). Sort `S_u` by `x` ascending if `u` is odd and descending if `u` is even; concatenate to a path `P` through all `n` points; close it with the edge from the last point to the first.

Segment length `<= |dx| + |dy|`.

*Horizontal total `X <= k'`.* Let `X_u` be the horizontal variation of `P` up to the end of `S_u`, and `p_u` the `x`-coordinate of the end point (max of `S_u` if `u` odd, min if even). Claim: `X_u <= u - 1 + p_u` (`u` odd), `X_u <= u - p_u` (`u` even). Base: `X_1 = max - min <= max`. Step odd to even: let `c = max, d = min` of `S_{u+1}`: `X_{u+1} = X_u + |p_u - c| + (c-d) <= u - 1 + p_u + |p_u - c| + c - d`, and `p_u + |p_u-c| + c = 2 max(p_u,c) <= 2`, giving `<= u + 1 - d`. Step even to odd: `e = min, f = max` of `S_{u+1}`: `X_{u+1} <= u - p_u + |p_u - e| + f - e`, and `|p_u - e| <= p_u + e` (both `>=0`) gives `<= u + f`. Final: `X <= k' <= k` (odd case `k'-1+p <= k'`, even case `k'-p <= k'`).

*Vertical total.* Inside `S_u` consecutive points differ in `y` by `<= w` (`m_u - 1` pairs). Between `S_u` (strip index `t`) and next nonempty `S_{u+1}` (index `t'`): `|dy| <= (t'-t+1) w`. Sum of connections in units of `w`: `(t_last - t_first) + (k'-1) <= (k-1) + (k'-1)`. Within: `n - k'`. Total `<= w(n + k - 2) <= n/k + 1`.

*Closing edge* `<= sqrt 2`.

Total `<= k + n/k + 1 + sqrt 2 < (sqrt n + 1) + sqrt n + 1 + sqrt 2 = 2 sqrt n + 2 + sqrt 2 < 2 sqrt n + 7/2`. (`n/k <= sqrt n`.) `n=0`: `L=0`.

Remarks. (i) Tightness for this tour: points in each strip split into two clusters at `x≈0` and `x≈1`, zigzagging in `y` by `~w`, sorted by `x` with tiny `x`-perturbations. Numerics: `L(strip tour) / sqrt n = 1.98` at `n=100..10000`. So `2 sqrt n` cannot be improved for this tour; Few's `sqrt(2n)` needs a different tour (not reproduced here; his statement is unverified by me). (ii) Compared with prior art `4 sqrt n + 4` (O'Keefe) this is a factor-2 improvement; BHH needs only some `C sqrt n + C'`, so the prior-art lemma suffices for the critical path. (iii) Random points: strip tour ratio ~1.10-1.14 `sqrt n`; true optimum ~0.7124 `sqrt n`.

### G5 (cells)
Order the `m^2` cells along the snake `c_1..c_{m^2}` (row by row, direction alternating), so consecutive cells share a side and the centres of `c_i, c_{i+1}` are at distance `1/m`. Let `c_{i_1}, .., c_{i_q}` be the nonempty cells (`q <= m^2`), `i_1 < ... < i_q`, with representatives `a_u in` cell `i_u`. Set `U_1 = cell i_1`, `U_{u+1} = U_u ⊔ cell i_{u+1}`. G3 with the points `a_u in U_u` and `a_{u+1}`:
`L(U_{u+1}) <= L(U_u) + L(cell i_{u+1}) + 2|a_u - a_{u+1}|`.
Distance: via centres and the triangle inequality, `|a_u - a_{u+1}| <= (i_{u+1} - i_u)/m + sqrt2/m` (each point is within `sqrt2/(2m)` of its centre; the centre path along the snake has length `(i_{u+1}-i_u)/m`). Sum over `u`: `sum (i_{u+1}-i_u) <= m^2 - 1` and `q-1 <= m^2 - 1` terms, so
`sum |a_u - a_{u+1}| <= (m^2-1)(1+sqrt2)/m < (1+sqrt2) m`.
Hence `L(p) <= sum_c L(p|_c) + 2(1+sqrt2) m`. Numerics: construction with nearest-neighbour cell tours gave at most `1.39 m` extra, bound `4.83 m`.

G5' follows from G0(b) (scale by `s`, translate).

Use in BHH (Poisson cells): with `phi(t) = E L(P_t ∩ Q)`, cells contain independent Poisson points whose rescalings are `P_{t/m^2} ∩ Q`; G5 + G0(b) give `phi(t) <= m phi(t/m^2) + 2(1+sqrt2) m`. Equivalently for `psi = phi/sqrt t`: `psi(s m^2) <= psi(s) + 2(1+sqrt2)/sqrt s`.

### G6
`L(p) <= L(p ⊔ q)` is G1. `L(p ⊔ q) <= L(p) + L(q) + 2 sqrt2` is G3 (all distances in `Q` are `<= sqrt2`, if `p,q` nonempty; else trivial); then `L(q) <= 2 sqrt|q| + 7/2` by G4. The single-point case is G2' (`r <= sqrt 2`).

Why needed: de-Poissonization/continuity (`phi(s+h) <= phi(s) + C sqrt h + C'`), and monotone interpolation between `k^2` and `(k+1)^2` for a.s. convergence (`L_{k^2} <= L_n <= L_{(k+1)^2}`).

### G7 (packing), square version (no pi)
Let `n>=2`; `r_i <= sqrt 2`. Put `rho_i = r_i / (2 sqrt2) <= 1/2` and the open sup-norm box `B_i = {x : |x - p_i|_inf < rho_i}` (square of side `2 rho_i = r_i/sqrt2`, area `r_i^2/2`).
Disjoint: if `x in B_i ∩ B_j`, `i != j`, then `|p_i - p_j|_inf < rho_i + rho_j <= max(r_i,r_j)/sqrt2 <= |p_i-p_j|_2/sqrt2 <= |p_i - p_j|_inf`, contradiction (`r_i, r_j <= |p_i-p_j|_2`; `|.|_2 <= sqrt2 |.|_inf`). Boxes with `r_i=0` are empty.
All `B_i ⊂ (-1/2, 3/2)^2`, area 4. So `sum r_i^2 / 2 <= 4`, `sum r_i^2 <= 8`.
(Disks `B(p_i, r_i/2)` inside `[-sqrt2/2, 1+sqrt2/2]^2` give `4(1+sqrt2)^2/pi = 7.42`.) Numerics (hill-climb, `n<=24`): max `4.0` (n=2 and n=4 corners).

### G8
`Delta_i in [0, 2 r_i]` (G2'), so `sum Delta_i^2 <= 4 sum r_i^2 <= 32`. Numerics (exact TSP, `n<=9`, incl. degenerate sets): max `sum Delta^2 = 10`, and `max sum Delta^2 / (4 sum r^2) = 1.0` (equality attained, e.g. `n=2`).

## 3. Lean plan

Architecture decision. The skeleton uses `Fin n`-families and `orderEmbOfFin`; shortcuts, merges and cells are all painful with `Equiv.Perm (Fin n)`. Recommended: add one **index-set tour** `tourOn (x : ι -> Pt) (s : Finset ι) : ℝ` defined as `inf` over `l : List ι` with `l.Nodup ∧ l.toFinset = s` of `cycCost x l` (`cycCost x l = (zip l (rotate l 1)).map (euclidDist ∘ x)).sum`, empty and singleton give 0). One bridge lemma `euclidTourLength x = tourOn x univ`, and `subTourLength x T = tourOn x T`. Then G1, G2, G3, G5 are statements on `Finset ι` with disjoint unions and need no re-indexing. Everything else (G4, G7) works on `Fin n -> Pt` directly.

| lemma | Lean sketch | Mathlib / prior art | size |
|---|---|---|---|
| bridge | `tourOn_univ : tourOn x univ = euclidTourLength x`; `exists_cycCost_eq`, `tourOn_le_cycCost` | `Defs` `exists_optimal_tour`; `List.Perm`, `List.finRange`; finiteness of `{l \| Nodup ∧ toFinset = s}` (lists of length `card s` over finite type: `List.finite_length_eq`/`Finite` lemma) | 100-150 |
| `cycCost_sublist` | `l' <+ l -> cycCost x l' <= cycCost x l` (rotate so same head; path cost shortcut by triangle) | prior art `cycleLen_sublist_le` (O'Keefe, MIT), `walkCost_le_of_sublist` (Mahdi, Apache-2.0); port to Lean 4.38 | 100 |
| G1 `tourOn_mono` | `s ⊆ t -> tourOn x s <= tourOn x t` (filter optimal list of `t` to `s`) ; corollary `euclidTourLength_removal_le` | `List.filter`, `List.Sublist` | 40 |
| G2 `tourOn_insert_le` | `i ∉ s, j ∈ s -> tourOn x (insert i s) <= tourOn x s + 2 d(x i, x j)` (rotate list to start at `j`; insert `i` after head) | `List.rotate`, `List.cons` calculus | 80 |
| G2' `nnDist` form | `euclidTourLength_insertion_nn_le` (existing skeleton stmt); `0 <= Delta <= 2 nnDist` | `Finset.exists_min_image`; unfold `nnDist` (`ciInf` on finite type) | 40 |
| G3 `tourOn_union_le` | `Disjoint s t -> a ∈ s -> b ∈ t -> tourOn x (s ∪ t) <= tourOn x s + tourOn x t + 2 d(x a, x b)` (list `la ++ lb` after rotations; triangle at both seams) | `List.rotate`, `List.Nodup` of append | 120 |
| G0 scaling/translation | `euclidTourLength_smul` (statement in skeleton needs `lam in R` or `0<=s`; keep `0<=s`), `_translate` | `tourLength_map_le` (Defs) twice with `s` and `s⁻¹`; `lam=0` separate | 60 |
| chain merge | `L(⋃ G_u) <= Σ L(G_u) + 2 Σ d(a_u, a_{u+1})` for disjoint `G_u` along a `List`/`Fin q` | induction on `q` from `tourOn_union_le`; `Finset.biUnion` | 80 |
| G5 cells | `tourLength_le_cellTourSum_add` with `C = 2(1+√2)`; snake enumeration of `range m ×ˢ range m`, cell distances, `Σ(i_{u+1}-i_u) <= m^2-1` | `Nat.floor` bounds (`Nat.floor_le`, `Nat.lt_floor_add_one`), `Finset.sum` telescoping | 250-350 |
| G5' | scaled version via G0 | | 40 |
| G6 | `euclidTourLength_union_sub_le` | G1, G3, G4 | 40 |
| G4, Route B (recommended) | reuse prior art `tourLength_unitSquare_le : <= 4√n+4` (MIT, `Asymptotics.lean` l.204, uses `euclidDist_le_l1`, `fin_sum_telescope`) | copy with licence header, port from v4.31 | 30-150 port cost |
| G4, Route A (optional sharpening) | `2√n + 7/2` via sorted strips + boustrophedon potential argument | `List.mergeSort`, `List.pairwise_mergeSort'`, `List.Pairwise` telescoping for sorted `x`; potential induction `X_u <= u-1+p_u` over the list of nonempty strips | 400-600 |
| G7 packing | `sum_nnDist_sq_le` with `C=8`: open sup-boxes `Set.pi univ (fun i => Ioo (a i) (b i))` in `Fin 2 -> R` or `Ioo ×ˢ Ioo` in `R×R` (`Pt` already has product volume); disjointness; `measure_biUnion_finset` + `measure_mono` | `MeasureTheory.volume_pi_Ioo`, `Real.volume_Ioo`, `Measure.prod_prod`, `measure_biUnion_finset` | 150-200 |
| G8 | `sum_sq_delta_le_32 : Σ (L x - L (x∘i.succAbove))^2 <= 32` | G2', G7 | 40 |

Totals: Route B about 800-1000 lines; adding Route A about 1300-1600. Critical path for BHH: bridge, G1, G2', G3, G0, G5, G6, G7, G8, plus the prior-art `4√n+4`.

Statement changes to make in the existing skeleton `Geometry.lean`:
1. `strip_bound` states `sqrt(2n)+C`: **not provable by this method** (the naive strip tour has worst case `~2 sqrt n`); replace with `<= 2*sqrt n + 7/2` (Route A) or `<= 4*sqrt n + 4` (Route B, already stated as `euclidTourLength_unitSquare_le`).
2. `tourLength_le_cellTourSum_add` is stated with `∃ C`; freeze `C = 2*(1+√2)` explicitly (still true as proven).
3. `sum_nnDist_sq_le` is `∃ C`; freeze `C = 8`.
4. `euclidTourLength_smul` hypothesis `0 <= s` is fine (the general `|lam|` form follows by symmetry).
5. `nnDist` as `⨅` over a subtype is fine for `n>=2` (finite nonempty), but state `nnDist_le : j ≠ i -> nnDist x i <= euclidDist (x i) (x j)` and `exists_nnDist_eq` early; every use needs them.

## 4. Pitfalls

* **Reverse inequality is false.** `sum_c L(p|_c) <= L(p) + C m` fails in general (an optimal tour may cross cell boundaries many times; a bound needs boundary-functional machinery, Yukich). BHH existence does not need it: with `psi(s m^2) <= psi(s) + C/sqrt s`, monotone `phi` and G6 continuity, `limsup psi <= liminf psi` (pick `s` near the liminf, `m = floor sqrt(t/s)`, `t/m^2 in [s, s(1+O(1/m))]`). Positivity of `beta` is a separate matter (lower bound).
* **Metric:** `ℝ × ℝ` has the sup metric in Mathlib. Only `euclidDist`/`euclidTourLength` may appear in statements; the sup-box argument in G7 must convert explicitly (`|.|_inf <= |.|_2 <= sqrt2 |.|_inf`).
* **Repeated points:** statements are for indexed families. Then `r_i = 0` for duplicates, boxes are empty (G7 fine), G2' still holds, and a.s. distinctness is never needed.
* **Cell boundaries:** a point on a shared edge is assigned to one cell by floor; all distance estimates use closed cells, so they hold. `p_1 = 1` goes to the last cell (`min (floor (x m)) (m-1)`).
* **Empty cells / empty strips:** snake chain uses only nonempty cells and spacing `i_{u+1}-i_u`; G4 vertical bound uses the gap `t'-t+1`. Sorting ties in `x` is arbitrary (only `|dy| <= (gap+1)w` and monotone `x` are used).
* **Small `n`:** `n=0,1` (`finRotate 1 = id`, sum is 0), `n=2` (`2d`). G2 needs `n>=2`, with `n=2` an equality case; `L_{n+1}-L_n <= 2 sqrt2` is for `n>=1`.
* **Efron-Stein form:** use `Var f <= sum_i E[(f - f_i)^2]` with `f_i = L(p_{-i})` independent of `X_i`; measurability of `L` is in prior art (`measurable_tourLength`); `L(p_{-i})` measurability needs the `succAbove` composition (measurable).
* **Strip bound `sqrt(2n)`:** do not promise. Few (1955) and Karloff are citations only; I did not check Few's proof and could not reconstruct it.
* **Potential-function induction (G4 Route A)** is the single delicate step; if Lean cost is too high use Route B. Both give the same BHH consequences (`C sqrt n`).
* **Lean 4.38 ports:** prior-art code is from v4.31-4.36 and was not compiled against our Mathlib.
