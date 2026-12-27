# REVIEW F: adversarial statement review, Track F (BHH upper bound, density)

Scope: all sorry statements in `BHHLean/Dens/*` (build re-run: `lake build BHHLean.Dens.Future` OK; sorry warnings only in Packing, TVPath, Coupling, TVCoupling, StratifyW x3, StratifyWId, GridApprox, Future x6, i.e. exactly the 9 + 6 listed). Python scratch: `/tmp/revF/t{1,2,3}.py`.

## Verdict: no required fixes. All 15 sorry-statements are true as stated; the DAG closes.

## Per-statement checks
- `sum_nnDist_sq_le` (k>=1): true. Duplicates give r=0 (empty box); boxes in [-1/2,3/2]^2 since r<=sqrt2; disjointness via ||.||_2<=sqrt2||.||_inf. Numeric max of sum r^2 is 4 (n=2 or 4 corners; hill-climb n<=10), bound 8 loose.
- `euclidTourLength_le_add_sqrt_card_ne`: true for n=0 (0<=7), n=1, D=0 (x=y), all-D (strip bound 4sqrtn+4), and `{x=y}=empty`. 4+2sqrt2=6.83<=7. Brute-force TSP n<=8, 5000 trials: always slack >= 0. Classical decidability instance is only used for `Fintype.card`.
- `exists_maximal_coupling`: true; tvDens = 1 - int min(f,g) because int_S f = int_S g = 1 (in `IsDens`). s=0 case gives f=g a.e. on S so dens f = dens g and the diagonal coupling works. {p.1 != p.2} is measurable. Statement uses `dens` (S-restricted), so values of f off S are irrelevant.
- `lawTour_le_of_coupling`: true for all n (n=0 trivial), s>=0 and hκ as `ofReal s`. a.e. membership in S for both coordinates follows from the marginals and hμ, hν. E sqrt D <= sqrt(ns) via AM-GM, also when ns=0 (D=0 a.s.).
- `stepMeasure_eq_dens`: true (m>0 forced by IsWeight; Ico cells, boundaries null as U and vol have no line atoms; equality as measures, not only a.e.).
- `sqrtInt_stepFun`: true: cell area m^-2, sqrt(m^2 w_j)=m sqrt w_j, so (1/m) sum sqrt w_j. w_j=0 fine.
- `isWeight_cellWeight`: true (cells are inside [0,1)^2, f>=0 everywhere, f integrable on S, [0,1)^2 =ae S).
- `stratified_identity_w`: true incl. n=0 (both sides 0 as a(0)=0), w_j in {0,1} (`coe_cellProbW` makes the clamp exact under IsWeight), and empty strata (euclidTourLengthOn of Fin 0 = 0 = a(0)).
- `tendsto_tvDens_stepDens`: true along all m (not only dyadic); m=0 irrelevant (eventually). Uniform continuity argument works for every m.
- Future (not this swarm), also true: `exists_closing` (re-derived pigeonhole: 2k>2g^2; sum_{u<r} 1/floor sqrt u <= 3 sqrt r checked numerically to r=1e5; brute force PS slack < 0), `sum_tour_le_tour_add_of_separated` (random + hill-climb brute force, M<=4, n<=8: max lhs-rhs = -0.03, never positive; 0<=s needed and present), `integral_sqrt_binomial_ge` (numeric min slack +0.73 over n<60), `lawTour_stepMeasure_ge` (all-n constant ok: E sqrt R <= sqrt(4 eta n) since 1-(1-2eta)^2<=4eta; 7m<=3.5m/eta needs eta<=1/2, present; gamma=2eta/m, s<=1/m), `liminf_step_ge`, `liminf_lawTour_density_ge`.

## DAG closure
- `limsup_lawTour_density_le`: uses D-TV (right direction: `tvDens f (stepDens m f)` matches `T m`), `stepMeasure_eq_dens` (definitional `stepDens = stepFun (cellWeight)`), `sqrtInt_stepFun`, `sqrtInt_stepDens_le`, D-grid. Closes.
- a.s. chain: Packing -> VarianceGen (n>=2 only, which is all AlmostSureGen needs) -> AlmostSureGen -> `ae_limsupLE_density` -> `bhh_density_upper`. Closes; `IsBHHConstant β -> hbeta` is fully proved (no sorry).
- Lower side (Future): needs `abs_sqrtInt_sub_le` (lower direction `S_m >= sqrtInt f - sqrt(2TV)`), NOT `sqrtInt_stepDens_le` (upper only); both available. D-TV is used with `tvDens_comm`. Closes.

## Non-vacuity
`isDens_one`/`dens_one`, `exists_iid_dens_sequence` (canonical `infinitePi`), `IsBHHConstant β` is inhabited (`exists_tendsto_expectedTourLength_div_sqrt`). Hypotheses are satisfiable; no `False`-implying combination found. `LimsupLE` is junk-free; `limsup` form uses 0<=L/sqrt n<=8 (n=0 handled).

## Notes (non-blocking)
1. `BHHLean.lean` imports `Dens.Future`, so the top-level build carries sorry warnings and `#print axioms` of any Dens theorem shows `sorryAx` until the 9 are closed; keep Future out of the root import if a sorry-free root is wanted.
2. Singular part of mu is not covered (statement is about `dens f`); documented, correct.
3. Hardest to formalize: TVPath (subtype indexing), Coupling (withDensity), StratifyW density; statements themselves need no change.
