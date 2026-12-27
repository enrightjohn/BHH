# BHHLean

Lean 4 + Mathlib (`leanprover/lean4:v4.38.0-rc2`) formalization of the Beardwood-Halton-Hammersley (BHH)
theorem for the random Euclidean TSP, with the concentration and tour-geometry results it needs.
No `sorry`, no custom axioms. Start with [docs/GUIDE.md](docs/GUIDE.md).

## What is proved
Let `L(x_1..x_n)` be the shortest closed tour length, `S = [0,1]^2`.
- **BHH, unit square** (`bhh_existence`, `Main.lean`): there is `beta` in `[1/(2 sqrt(2 pi)), 4]` such
  that for any iid uniform `X_i` in `S`, `L_n / sqrt n -> beta` a.s. and in `L^2` (`IsBHHConstant`, `IsBHHConstantL2`).
- **Dimension d >= 2** (`Dim.bhh_existence_dim`): same on `[0,1]^d`, normalised by `n^((d-1)/d)`.
- **Densities on `S`** (`Dens.bhh_density`, `Dens.bhh_density_unconditional`): for iid `X_i` with density `f`,
  `L_n / sqrt n -> beta * int_S sqrt f` a.s. and in `L^2`. Upper half: `bhh_density_upper`;
  lower half: `liminf_lawTour_density_ge`. `bhh_density` takes the 2D limit (`beta`) as hypothesis;
  `bhh_density_unconditional` discharges it with `bhh_existence`.
- **Concentration**: McDiarmid (`mcdiarmid_two_sided`), Efron-Stein (`efronStein`), versions for non-identical
  marginals (`McDiarmidGeneral.lean`, `mcdiarmid_pi_*`, `efronStein_pi`).
- **Nearest neighbour**: `NN <= (ceil(log2 n)+1)/2 * OPT` in any metric (`nnCost_le`, Rosenkrantz-Stearns-Lewis);
  ratio unbounded (`NNLower.nn_ratio_unbounded`) and `>= (1/8) log n` (`nn_ratio_log`).
- **MST**: `MST <= OPT <= 2 MST` (`mstWeight_le_tourLength_le_two_mul`, `MST.lean`).

## Build and check
`lake build BHHLean` (~18.6k jobs). In a scratch file importing `BHHLean`, run
`#print axioms BHHLean.bhh_existence` (also `Dim.bhh_existence_dim`, `Dens.bhh_density_unconditional`).
Expected: only `propext, Classical.choice, Quot.sound` (see `docs/proofs/HYGIENE.md`, `AXIOM_AUDIT.md`).

## Repo map
| Module | Result |
|---|---|
| `Defs`, `Main` | tours, uniform measures, `IsBHHConstant`; `bhh_existence` |
| `Concentration`, `EfronSteinAux`, `McDiarmidGeneral` | McDiarmid, Efron-Stein |
| `NearestNeighbor`, `NNLower`, `NNLowerLog` | RSL bound, tightness |
| `MST` | `MST <= OPT <= 2 MST` |
| `TourGeom*`, `CellSubadd`, `Stratify*` | strip bound `4 sqrt n + 4`, cell inequalities |
| `NNTail*`, `Growth`, `Binomial`, `ACL`, `Variance`, `AlmostSure` | NN-distance tail, growth, almost-subadditive limit, variance, a.s./`L^2` |
| `Dim/*` | dimension d versions of the above |
| `Dens/*` | densities: `UpperDensity`, `Future` (lower half, `bhh_density`), `Unconditional`, `Final` |
## Proof strategy (Poisson-free)
1. Strip bound: any `n` points in `S` have a tour of length `<= 4 sqrt n + 4`, so `a_n = E L_n <= 4 sqrt n + 4`.
2. Cell inequalities: cut `S` into cells, tour each, merge; gives approximate subadditivity of `a_n`.
3. Nearest-neighbour distance tails and monotonicity-type growth bounds control the error terms.
4. An almost-subadditive-sequence lemma (ACL) gives `a_n / sqrt n -> beta` without Poissonization.
5. Efron-Stein: replacing one point changes `L` by `O(nn-distance)`, so `Var L_n <= C` (bounded).
6. Chebyshev along `n = k^2` plus monotone sandwich gives a.s. convergence; variance gives `L^2`.
7. Densities: approximate `f` by step functions on grids (upper and lower halves). Dim d: same chain, `n^((d-1)/d)`.
## Not proved
- The value of `beta` (only `1/(2 sqrt(2 pi)) <= beta <= 4` in 2D); no better numerics.
- Densities: only on the unit square (compact support), a genuine density `f` (no singular part), no
  unbounded support; no rates of convergence anywhere.
- Independent kernel replay (`lean4checker`) was not run; only the build-time kernel check and `#print axioms`.
- Faithfulness of statements was checked by review (`docs/proofs/FAITHFULNESS*.md`), not by a formal spec.

## Credits and prior art
- `devinokeefe/travelling-salesman-constant-bounds` (MIT, (c) 2026 Devin O'Keefe): the definitions are
  chosen to match theirs; `BHHLean/TourGeomAux_strip.lean` is ported from their `tourLength_unitSquare_le`
  (MIT notice kept in the file header).
- McNelly (Christofides, MST <= OPT) and `mahdi-jfri` (metric TSP shortcutting): surveyed as references; the Lean
  proofs here were written fresh, no code copied.
- Mathematics: Beardwood-Halton-Hammersley (1959), Steele (1981/1997), Rosenkrantz-Stearns-Lewis (1977),
  Pritchard (arXiv cs/0702114, NN lower-bound family).
