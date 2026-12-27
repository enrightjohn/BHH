# SKELETON X: BHH for densities in dimension d >= 2 (Track X, namespace `BHHLean.DimDens`)

Folder `BHHLean/DimDens/`, plan `X1_dim_dens.md`. No existing file edited; `import BHHLean.DimDens.Final` appended to `BHHLean.lean`. Every module builds (`lake build BHHLean.DimDens.<M>`); 51 `sorry` remain, all in the leaves below. Names of `Dim` are written `Dim.*` (root `BHHLean` has 2D `Pt`, so no `open Dim`).
Headline (`Final.bhh_density_dim`, `Future.bhh_density_dim_of_beta`): `d >= 2`, `IsDensD d f`, iid `X` with law `densD d f`: `L_n/n^((d-1)/d) -> beta * powInt d f` a.s. and in L2; `BetaLim d beta` is the hypothesis form, discharged by `Dim.exists_tendsto_expectedTourLength_div_pow`; same beta as `Dim.IsBHHConstant`, `powInt d 1 = 1`. Glue from the leaves is proved: `Final`, `Future` (liminf, equality, a.s./L2), `UpperDensity` (limsup, a.s., canonical sequence).

| Module | Content | State |
|---|---|---|
| Defs | `lawTourD, densD, IsDensD, tvDensD, powInt, BetaLim`, `powInt_one`, `densD_one`, strip bound | proved |
| Packing | sup-box packing, power mean: `sum_nnDist_sq_le` (`<= 4 d n^((d-2)/d)`) | 7 sorry |
| VarianceGen | `variance_euclidTourLength_le_gen` (`<= 16 d n^((d-2)/d)`, any law) | proved from Packing |
| AlmostSureGen | `VarBound`, centring, sandwiches, a.s./limsup/liminf/L2 from expectation | 6 sorry, `map_firstN_eq_gen` proved |
| Coupling, TVPath, TVCoupling | D-TV_d: `abs_lawTourD_sub_le <= c_S (n TV)^alpha + 2 sqrt d` | proved (ports of Dens) |
| StratifyW | `IsWeightD, cellLawD, stepMeasureD, cellSetD, stepFunD, stepDensD`, density, `powInt_stepFunD` | 9 sorry |
| StratifyWId | S1 `stratified_identity_wD`, `cellMap_pi_map_wD`, S2 `lawTourD_stepMeasureD_le` | 3 sorry |
| StepUpper | AM-GM binomial, `S_m <= 1`, affine bound, `limsup_stepD_le` | 5 sorry |
| GridApprox | `tendsto_tvDensD_stepDensD`, rpow Holder, `abs_powInt_sub_le` | 5 sorry |
| UpperDensity | `limsup_lawTourD_density_le` (proved from the above), `ae_limsupLE_densityD` | glue proved |
| PathClosing | D-PS_d: `exists_closing`, greedy `merge_step`, `Nat` pigeonhole `g^d < k` | 6 sorry |
| SeparatedSuper | D-SA_d, optimization `rpow_mul_le_linear_add`, power mean, constant identity | 4 sorry |
| StepLower | ring lemma `sum_tour_cells_le`, `integral_rpow_binomial_ge`, expectation wrapper, `liminf_stepD_ge` | 6 sorry |
| Future, Final | liminf for densities, equality, unconditional wrapper, non-vacuity | proved from the above |

## Statement choices and doubts
- Boxes are coordinatewise: `y i j in Icc (a j) (a j + s)`; separation uses `Dim.euclidDist`, never the sup metric.
- D-PS constant `sqrt d * s * (2d/(d-1) * r^alpha + 1)`, D-SA constant `2^d (sqrt d)^d/(d-1) * s^d M/gamma^(d-1) + sqrt d * s * M`, ring constant `C_d = 3 sqrt d + 2 (sqrt d)^d/(d-1)`: self-derived in X1 and re-derived here (SA optimization and `C_d` algebra checked by hand, `sa_constant_eq`); the critic should still re-derive the PS sum `sum_{u<=r} u^(-1/d) <= r^alpha/alpha`.
- Numerics redone: `g(u) = 1 + a(u-1) - u^a <= (u-1)^2` on a grid, `a in (0.001, 0.999)`, max excess 0; exact binomial sums `E N^a >= (np)^a - 1` for `a in {0.01,...,0.99}`, min slack 0.055.
- All `StratifyW*` statements carry `1 <= d` (for `d = 0`, `powInt_stepFunD` is false: `alpha 0 = 0` in Lean).
- `0 <= s` is needed in D-SA (empty index type), as in SKELETON_F doubt 2; `powInt_nonneg` needs `0 <= f` (real rpow of negatives is not nonnegative).
- `SepSuperD d` (universe-0 hypothesis form of D-SA) is used in `StepLower`/`Future` to avoid universe trouble; discharged by `sepSuperD_of_separated`.
- Risk ranking of leaves: PathClosing (counting, `Fin d -> Fin g` pigeonhole) ~ SeparatedSuper (cyclic blocks) > StepLower pointwise ring lemma > StratifyW density / GridApprox > Packing > the rest.
- Not covered: singular part, unbounded support, rates, `d = 1`, bridge to `Dens.bhh_density` at `d = 2`.

Fix (review): `PathClosing.inv_g_le` gained `(hk1 : 2 <= k)`; without it `k = 0` makes the claim false. Caller `merge_step` has `k >= 2`.
