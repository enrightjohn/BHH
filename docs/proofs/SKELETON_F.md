# SKELETON F: BHH upper bound for a density (Track F, D2 "one swarm-day")

All in `BHHLean/Dens/*.lean`, namespace `BHHLean.Dens`; no existing file edited; one line `import BHHLean.Dens.Future` appended to `BHHLean.lean`. `lake build BHHLean.Dens.Future` passes. Headline: `bhh_density_upper (hβ : IsBHHConstant β) (hf : IsDens f) ... : ∀ᵐ ω, limsup L_n/√n ≤ β * sqrtInt f` (also `hbeta`-form `ae_limsup_density_le`, junk-free `ae_limsupLE_density`).

| module | targets (sorry = open) | status |
|---|---|---|
| Defs | `lawTour, dens, IsDens, tvDens, sqrtInt, LimsupLE, LiminfGE`, `isDens_one`, `dens_one`, `ae_mem_unitSquare_pi_gen`, `memLp_euclidTourLength_gen`, `lawTour_le_strip` | proved |
| Packing | `sum_nnDist_sq_le` (D-Var/G7, sum r_i^2 <= 8) | sorry |
| VarianceGen | `variance_euclidTourLength_le_gen` (Var <= 32, any law on S) | proved from Packing |
| AlmostSureGen | `map_firstN_eq_gen`, `ae_tendsto_sub_div_k_sq_gen`, `limsupLE/liminfGE_div_sqrt_of_monotone_sq`, `ae_limsupLE/liminfGE_of_expectation_*`, `ae_tendsto_of_expectation_limit_gen`, `tendsto_L2_of_expectation_limit_gen` | proved from VarianceGen |
| TVPath | `euclidTourLength_le_add_sqrt_card_ne` (L x <= L y + 4 sqrt D + 7) | sorry |
| Coupling | `exists_maximal_coupling` | sorry |
| TVCoupling | `lawTour_le_of_coupling` (sorry); `lawTour_le_add_tvDens`, `abs_lawTour_sub_le` (D-TV, proved glue) | 1 sorry |
| StratifyW | defs `cellLaw, cellPairW, stepMeasure, cellProbW, cellSet, stepFun, stepDens`; open: `stepMeasure_eq_dens`, `sqrtInt_stepFun`, `isWeight_cellWeight`; rest proved | 3 sorry |
| StratifyWId | `stratified_identity_w` (S1, sorry); `cellMap_pi_map_w`, `lawTour_stepMeasure_le` (S2) proved | 1 sorry |
| StepUpper | `integral_sqrt_binomial_le`, `lawTour_stepMeasure_le_sqrt`, `limsup_step_le` (D-step+) | proved from StratifyW(Id) |
| GridApprox | `tendsto_tvDens_stepDens` (D-grid, sorry); `abs_sqrtInt_sub_le`, `sqrtInt_stepDens_le`, `integral_sqrt_le_sqrt_integral` proved | 1 sorry |
| UpperDensity | `limsup_lawTour_density_le` (D-up, expectation), `ae_limsupLE_density`, `ae_limsup_density_le`, `tendsto_expectedTourLength_of_isBHHConstant`, `bhh_density_upper`, `exists_iid_dens_sequence` | proved from the above |
| Future | NOT this swarm: `exists_closing` (D-PS), `sum_tour_le_tour_add_of_separated` (D-SA), `integral_sqrt_binomial_ge`, `lawTour_stepMeasure_ge`, `liminf_step_ge`, `liminf_lawTour_density_ge` (all sorry); `tendsto_lawTour_density`, `bhh_density` (equality, a.s. + L^2) proved glue | 6 sorry |

Open this swarm: Packing, TVPath, Coupling, TVCoupling, StratifyW (3), StratifyWId (1), GridApprox (1) = 9 independent sorries. Everything else compiles and is proved modulo them (`#print axioms` of the headline will show `sorryAx` until closed).

## Design choices
- `beta` enters only through `hbeta : a(n)/sqrt n -> beta` (the `bhh_existence` constant); `IsBHHConstant beta -> hbeta` is proved (uniqueness of the a.s. limit on `unitSquareInf` + T1).
- "limsup <= c" is stated junk-free as `LimsupLE u c := forall eps>0, eventually u n <= c+eps`; `Filter.limsup` of an unbounded real sequence is junk. The `limsup` form is derived using `0 <= L_n/sqrt n <= 8`.
- `IsDens`: measurable, `0 <= f` everywhere, integrable on S, `int_S f = 1`; `dens f = (vol|_S).withDensity (ofReal f)`. Singular part of mu is not covered (as in the doc).

## Doubts / doc corrections
1. DOC GAP (AlmostSureGen): the table gives only the `Tendsto` form (`ae_tendsto_of_expectation_limit_gen`, hypothesis `lawTour mu n/sqrt n -> c`). D-up only knows `limsup a_f(n)/sqrt n <= beta int sqrt f`, so that form cannot be applied. Added limsup/liminf forms and the centring lemma (needs no hypothesis on a_mu).
2. D-SA needs `0 <= s`: for empty `iota`, `s<0`, RHS `9 s^2 M/(2 gamma) + sqrt2 s M` can be negative while LHS = 0 (FALSE as stated in the doc). Fixed in `Future.sum_tour_le_tour_add_of_separated`.
3. Doc §2.4 drops the factor beta: it is `limsup g_f <= beta int sqrt f + beta sqrt(2 TV) + 4 sqrt TV`; harmless (-> 0), proved with the factor. `S_m <= 1` (Cauchy-Schwarz, `sum_sqrt_weight_le`) is needed in D-step+ to absorb eps; not mentioned.
4. `stratified_identity` hypothesis `1 <= n` is unnecessary (n=0 true); dropped in `_w`.
5. Re-derived and found correct: D-Var constants (boxes in [-1/2,3/2]^2, 4*8=32), D-TV (4+2sqrt2 <= 7, AM-GM `E sqrt D <= sqrt(ns)`), D-step+ affine bound, PS (g = floor sqrt(k-1), sum 1/floor sqrt u <= 3 sqrt r), SA (K accounting, a^2/(4 gamma) with a = 3 sqrt2 s sqrt M gives 9 s^2 M/(2 gamma)), ring estimate (7m <= 3.5 m/eta for eta<1/2, E sqrt R <= sqrt(4 eta n), 4*2 = 8). Coupling `s = 0` and `w_j = 0 / 1` cases are covered by the statements.
6. Risk ranking of open pieces: TVPath (subtype-indexed G3/G1 bookkeeping) ~ Coupling (maximal coupling via withDensity) > TVCoupling (iid coupling, E D <= ns) > StratifyW density (`vol_slice`/`key1D` with weights) > D-grid > Packing > StratifyWId (copy of `integral_stratum_z`).
