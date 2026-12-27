# BETA scout: improving the rigorous range of the 2D TSP constant (scouting note, no Lean written)

Notation: `a_n = E L_n` (`expectedTourLength`), `β = lim a_n/√n`, `N(x) = Σ_i d_i` (`nnSum`, first-neighbour distances), `d_i^{(2)}` second-neighbour distance (with multiplicity).
Python scratch: `/tmp/beta_scout/sim.py`, `strip.py` (`python3 -I`, numpy only; scipy is not installed here).
Literature numbers below are recalled from memory, UNCHECKED, sanity targets only. `PriorArt.lean` states `0.6509 <= β <= 0.8549` as a hypothesis; none of that is used here.
Note: `TourGeomAux_strip.lean` (the `4√n+4` strip bound) is a PORT of an external repo (header says so), so the current `β <= 4` is not an independent derivation. U0 below gives an independent `β <= 2` that does not touch it.

## 1. Where the current bounds come from

**Lower `c0 = 1/(2√(2π)) ≈ 0.1995`** (`expectedTourLength_ge`, `integral_nnDistTo_ge`).
1. `Σ_i d_i <= L` (`sum_nnDist_le_euclidTourLength`, G5): each vertex's outgoing tour edge has length `>= d_i`. Factor is honestly 1 (not 1/2): `L = Σ_i e_out(i)`.
2. Exchangeability: `E Σ d_i = n E d(z; y_1..y_{n-1})`.
3. Union bound `P(d < r) <= k π r²` (disc area `<= π r²`), so `E d >= r(1 - kπr²)`. At `r = 1/√(2π n)`, `k = n-1`: `E d >= r/2 = 1/(2√(2π n))`. The constant is lossy only through this union bound; the exact limit is 1/2 (the factor `1/√(2π)` is the loss).

**Upper `4`** (`expectedTourLength_le_strip`, `euclidTourLength_unitSquare_le`, port): `k = ⌊√n⌋+1` strips of height `1/k`, lexicographic (strip, x) order. In-strip edge `<= Δx + 1/k`; telescoped signed `Σ Δx <= 1`; each strip change costs `<= 3` (compensates the negative signed `Δx` by 1, plus `Δx <= 1`, plus `Δy` terms). Total `<= 1 + n/k + 3(k-1) + 2 <= 4√n + 4`. Sanity: with `k` optimised, constants `n/k + 3k` give `2√3 = 3.46`; the cross-strip cost is really `2 + 2/k` per strip, giving `2√2 = 2.83`. Both are dominated by U0.

**Used by the MST/Steiner constants:** `β_M >= 1/4` is `N <= 2 MST` (`nnSum_le_two_mul_mstE`) + proved Clark-Evans `E N_n/√n -> 1/2` (`tendsto_expectation_nnSum`). `β_T/2 <= β_S, β_M <= β_T` is `MST <= OPT <= 2 MST`, `S <= OPT <= 2S`.

**Observation:** the proved Clark-Evans limit 1/2 (`ClarkEvans/Expect.lean`, no sorry) is NOT yet used in `Main.lean` for the TSP bounds. The easy gains below are mostly glue.

## 2. Candidate improvements (each derivation spelled out)

### L1. `β >= 1/2` (glue, ~50-80 Lean lines)
`L >= N` (G5, factor 1). So `a_n/√n >= E N_n/√n -> 1/2` (`tendsto_expectation_nnSum`), and `a_n/√n -> β`; `le_of_tendsto_of_tendsto` gives `β >= 1/2`. Needs: bridge `nnSum x = Σ nnDist` on `Fin (m+1)` (`nnSum_eq_sum_nnDist`), `integral_mono` as in `expectedTourLength_ge`. No new mathematics. (Carries to every BHH constant `βT`: `βT >= 1/2` via the canonical sequence as in `mstConstant_tsp_bounds`, or just state it for the `bhh_existence` β.)

### L2. `β >= 5/8 = 0.625` (medium, ~600-900 lines)
Lemma A (deterministic, `n >= 3`): `L >= (1/2) Σ_i (d_i + d_i^{(2)})`. Proof: `L = (1/2) Σ_i (e_in(i) + e_out(i))`. For `n >= 3` the two tour neighbours of `i` are two distinct indices, so their distances `a <= b` satisfy `a >= d_i`, `b >= d_i^{(2)}` (second smallest of the multiset of distances to the other points). Ties and duplicate points are fine. Needs the `cycleLength` index bookkeeping (`finRotate`, `σ`), ~150-200 lines; `nn2To` (second neighbour, `Delete`-style `⨆ i, nnDistTo z (y ∘ i.succAbove)`) already exists in `ClarkEvans/Defs.lean`, with `nnDistTo_le_nn2To`.
Lemma B (Clark-Evans for the second neighbour): `E d^{(2)}_n √n -> 3/4`. Same proof as `Expect.lean`: `P(d^{(2)} > r | z) = (1-A)^k + kA(1-A)^{k-1}`, rescale `r = s/√n`, `A -> π s²/n` in the interior, so the limit is `∫_0^∞ e^{-π s²}(1 + π s²) ds = 1/2 + π · (1/(4π)) = 3/4` (`∫ s² e^{-π s²} = 1/(4π)`). Domination: quarter-disc `A >= π r²/4` (existing `jointB_tail` machinery) gives `(1+kA)(1-A)^{k-1} <= C e^{-(k-1)A/2}`. Cost ~350-500 lines (copy-modify `Expect.lean`, `ExpectTail.lean`).
Result: `β >= (1/2)(1/2 + 3/4) = 5/8`. (Recalled, unchecked: 0.625 is the classical first lower bound in the literature.)
This is also the optimum of "per-vertex local" arguments; going beyond needs global structure (new mathematics).

### L3. `β_M >= 1/2` (improves the 1/4; ~150-250 lines)
`N <= 2 MST` wastes a factor 2. Rooted version: `MST >= Σ_{v ≠ r} d_v >= N - √2`. Proof without acyclicity: let `T` be a connected spanning edge set, root `r`, BFS distance `ρ`. Each `v ≠ r` has a neighbour `p(v)` with `ρ(p(v)) = ρ(v) - 1`; the edge `{v, p(v)}` is incident to `v`, hence `>= d_v`. The map `v -> {v,p(v)}` is injective (if `{v,p(v)} = {u,p(u)}` with `u ≠ v` then `u = p(v)`, `v = p(u)`, contradicting strict `ρ` decrease). So `Σ_{v≠r} d_v <= weight(T)`. Then `β_M >= 1/2`, and also `β_T >= β_M >= 1/2` (consistent with L1). Template: `RandMST/Half.lean`.
Steiner: the same factor-1 trick fails (a terminal's incident edge may end at a Steiner point). Disc argument: discs `B(v, d_v/2)` are pairwise interior-disjoint, the tree must leave each (contains `>= d_v/2` of length inside), so `S >= N/2` and `β_S >= 1/4`: equal to the current `β_T/2 >= 1/4` after L1. Better Steiner needs the Gilbert-Pollak/Du-Hwang type ratio (recalled `√3/2`, unchecked, hard; new mathematics).

### U0. `β <= 2` and `β_M <= 1` (insertion + Clark-Evans, ~150-250 lines)
Insertion: `L(x_1..x_{k+1}) <= L(x_1..x_k) + 2 d(x_{k+1}; x_1..x_k)` (G2, `euclidTourLength_le_succAbove_add`). Taking expectations, `a_{k+1} - a_k <= 2 e_k`, `e_k = E d(z; y_1..y_k)`. By exchangeability `e_k = E N_{k+1}/(k+1)`, so `e_k √k -> 1/2` by `tendsto_expectation_nnSum`. Given `ε`, for `k >= K`: `a_{k+1} - a_k <= (1+2ε)/√k`; sum: `a_n <= a_K + (1+2ε) Σ_{k<n} k^{-1/2} <= a_K + 2(1+2ε)√n`. So `limsup a_n/√n <= 2`, `β <= 2`. Same for MST with `mstE_le_add_nnDist` (insertion costs `d`, not `2d`): `β_M <= 1`; with `L <= 2 MST` (`euclidTourLength_le_two_mul_mstE`) this re-derives `β <= 2` independently. Steiner: if `expectedSteiner_succ_le` is proved through `S(k+1) <= S(k) + d` (insertion by one segment, check) then `β_S <= 1`.
Lemmas: (i) `e_k` identity (exists: `integral_nnDist_eq`, `expectedTourLength_succ_le` proof already does half of this); (ii) real analysis: `b_k √k -> c`, `a_{k+1}-a_k <= b_k` implies `limsup a_n/√n <= 2c` (~60 lines).
Loss analysis: factor 2 from insertion `|xu|+|xw|-|uw| <= 2|xu|` (true average is much smaller); factor 2 again from `Σ k^{-1/2} ~ 2√n`.

### U1. Strip methods in expectation (substantial)
Strips of height `w = c/√n`, `n` points sorted by `x` in each strip, boustrophedon with virtual boundary points (so total horizontal length is exactly 1 per strip, vertical connectors `O(w)`); the deterministic version already gives `2√n + O(1)` (`k + n w + O(1)` with `w = 1/k`, `k ≈ √n`), i.e. the same `β <= 2` as U0 (~200 lines, no gain).
Expectation gains (Poisson heuristic, `G ~ Exp(1)` the x-gap in units of `1/(n w)`, `T = |U-V|` the vertical difference of two uniforms in the strip, independent):
* L1 form (edge `<= |Δx| + |Δy|`): horizontal total `1/w`, `E|Δy| = w/3`, so `E L <= 1/w + n w/3 + O(1)`; optimum `w = √(3/n)` gives `2/√3 = 1.1547`.
* Jensen/AM-GM form: `E sqrt(a²+h²) <= sqrt(E a² + E h²)` with `E a² = 2m²`, `E h² = w²/6`: constant `sqrt(2/c² + c²/6)`, optimum `c² = 2√3`: `1.0746`.
* Exact: `min_c E sqrt(G²/c² + c² T²) = 0.9213` at `c² ≈ 2.98` (Monte Carlo 4M samples; recalled literature value 0.9204 at `c² = 3`, unchecked, so MC is consistent).
Needed lemmas: y-residual within strip is uniform and independent of (strip, x) (change of variables `(x, y) -> (x, s, r)`); order-statistics expectation of consecutive pairs (exchangeability over sorted order in a strip); Dirichlet second moment `E a² = 2/((n_j+1)(n_j+2))` for Jensen; boundary and `n_j = 0, 1` cases; strip counts are random (binomial), so Jensen over `n_j` too. Estimate: 900-1500 lines for 1.1547; +400-600 for 1.0746; the exact 0.9213 needs sorted-gap integrals `E sqrt` (Beta/Exp integrals, hard to formalize; est. 2000+).

## 3. Numerics (sanity, upper estimates only for L)
Uniform square, `n` points, averaged over reps (boundary bias makes all finite-`n` values high):

| n | 2-opt + Or-opt `L/√n` | MST/√n | `Σd_i/√n` | `Σ(d_i+d_i^{(2)})/(2√n)` | Hilbert curve |
|---|---|---|---|---|---|
| 100 | 0.7965 | 0.6695 | 0.5137 | 0.6523 | 1.0486 |
| 300 | 0.7888 | 0.6626 | 0.5082 | 0.6390 | 1.0260 |
| 1000 | 0.7773 | 0.6574 | 0.5039 | 0.6332 | 1.0113 |
| 2000 | 0.7778 | 0.6558 | 0.5098 | 0.6352 | 0.9932 |

(reps 20, 10, 5, 3.) Checks: `Σd/√n -> 1/2` from above (Clark-Evans, correction `~0.2/√n`); `Σ(d1+d2)/2√n -> 0.625` from above; MST consistent with `β_M ≈ 0.633` (recalled, unchecked) and `>= 1/2`, `<= 1`; `L/√n ≈ 0.778 >= 0.625` and `<= 2`; heuristic tour is an upper estimate of `E L` (true finite-`n` `E L/√n` slightly lower, literature `β ≈ 0.7124` recalled, unchecked, plausible since 2-opt+Or-opt is typically ~5% above optimal). Strip heuristic with `c² = 2√3`, boustrophedon, real tours: 0.971 (n=1000), 0.943 (4000), 0.933 (16000) approaching the exact-strip 0.9213 from above, consistent with U1. No bound is violated: `0.5 <= 0.625 <= 0.7124 <= 0.9213 <= 1.0746 <= 1.1547 <= 2`.

## 4. Ranked recommendation

| Rank | Item | Result | Lean lines | New math? |
|---|---|---|---|---|
| 1 | L1 `L >= N` glue | `β >= 1/2` | 50-80 | no |
| 2 | U0 insertion + Clark-Evans | `β <= 2`, `β_M <= 1` (and `β_S <= 1` if the Steiner insertion is segment-based) | 150-250 | no |
| 3 | L3 rooted MST charging | `β_M >= 1/2` | 150-250 | no |
| 4 | L2 `d1+d2` | `β >= 5/8` | 600-900 | no (classical) |
| 5 | U1 strip expectation (L1 form) | `β <= 2/√3 = 1.1547` | 900-1500 | no, but heavy measure theory |
| 6 | U1 Jensen | `β <= 1.0746` | +400-600 | no |
| 7 | exact strip | `β <= 0.9213` | 2000+ | borderline |
| beyond | matching literature (lower `~0.7`, upper `~0.8`) | | | yes: Held-Karp/lattice packing lower bounds, refined space-filling/matching-based upper bounds |

Worth a swarm now: ranks 1-4 in one batch (together `[5/8, 2]` for TSP, `[1/2, 1]` for MST, ~1000-1500 lines; ranks 1-3 are small and can go to a single agent). Rank 5 is a separate, riskier swarm (gains `2 -> 1.155`). Steiner lower bound beyond `1/4` needs new mathematics (Steiner ratio).
Best provable improvement with moderate effort: **range `[1/2, 2]` from ranks 1-2 (about 250 lines), `[5/8, 2]` with rank 4**, versus the current `[0.1995, 4]`.
