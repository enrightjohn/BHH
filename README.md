# BHH

Lean 4 + Mathlib (`leanprover/lean4:v4.38.0-rc2`) formalization of the Beardwood-Halton-Hammersley (BHH)
theorem for the random Euclidean TSP, with the concentration and tour-geometry results it needs.
Full build: 0 `sorry`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`). New here? The explainer below has the picture; the reading guide is [docs/GUIDE.md](docs/GUIDE.md).

## The theorem in one picture

Drop `n` points uniformly at random in a unit square, and let `L_n` be the length of the shortest closed tour through all of them (the travelling salesman problem). More points means a longer tour, but the points also get closer together, and `L_n` grows like `√n`. The Beardwood–Halton–Hammersley theorem (1959) says there is a constant `β` with

    L_n / √n  →  β      (almost surely, and in mean square)

Nobody knows the exact value of `β`. This repository proves in Lean that the limit exists, and brackets `β` between `5/8` and `0.946`.

![tours growing with n](docs/bhh/tours_grow.gif)

Each frame is a fresh random instance. The orange band is the range for `β` proved here. The tours come from nearest-neighbour plus 2-opt, a heuristic, so they are somewhat longer than the shortest tour, and small `n` has boundary effects. The plots illustrate the theorem and do not estimate `β`.

![convergence of L_n/√n and the spread of L_n](docs/bhh/convergence.png)

Left: `L_n/√n` falls inside the band and flattens (mean of 30 instances per `n`). Right: the standard deviation of `L_n` itself stays roughly constant as `n` grows; the proof uses the Efron–Stein inequality for this. More: [docs/bhh/](docs/bhh/README.md).

## Headline
- The limit exists. For `n` iid uniform points in the unit square, `L_n/sqrt n -> beta` almost surely and in `L^2`.
  Extended to dimension `d`, to densities, to laws with a singular part, and to unbounded support under `E|X|^(2+delta) < inf`.
- `beta` is bracketed with our own proofs: `5/8 <= beta <= 0.946` (TSP), `1/2 <= beta_M <= 1` (random MST),
  `5/16 <= beta_S <= 1` (Steiner tree). The value of `beta` is not determined.
- Prior art. Earlier Lean repos worked on constants and bounds and assumed the limit exists. To our knowledge this is the
  first Lean proof that it exists. Existence on paper is classical (Beardwood-Halton-Hammersley, Steele); the formal proof is what is new.

## Results
`L_n` = shortest tour of `n` iid points, `S = [0,1]^2`. File paths are under `BHH/`.
| Theorem | File | Meaning |
|---|---|---|
| `bhh_existence` | `Main` | uniform on `S`: `L_n/sqrt n -> beta` a.s. and in `L^2` |
| `Dim.bhh_existence_dim` | `Dim/Main` | same on `[0,1]^d`, `d >= 2`, normalised by `n^((d-1)/d)` |
| `Dens.bhh_density_unconditional` | `Dens/Final` | density `f` on `S`: limit `beta * int_S sqrt f` |
| `Dens.bhh_density_general_unconditional` | `Dens/General` | any law on `S`, singular part allowed: `beta * int sqrt(acDens mu)` |
| `Dens.bhh_density_general_square` | `Dens/GeneralSquare` | law supported in `[-R,R]^2`, given the 2D limit `beta` |
| `Dens.bhh_moment_ae`, `Dens.bhh_moment_L2` | `Dens/Unbounded` | unbounded support, `E\|X\|^(2+delta) < inf`: a.s. and `L^2` limit, given `beta` |
| `Dens.bhh_lower_general` | `Dens/UnboundedLower` | liminf bound `beta * sqrtLint mu` for any law, given `beta` |
| `Dens.not_bounded_of_infinite_second_moment` | `Dens/Necessity` | `E\|X\|^2 = inf` implies `limsup L_n/sqrt n = inf` a.s. |
| `BetaHat.bhh_bounds_hat` | `BetaHat/Main` | `5/8 <= beta <= 0.946` (hat-weighted chord majorant on 5 nodes) |
| `BetaStrip.bhh_bounds_strip_J`, `..._L` | `BetaStrip/Main` | `beta <= (4/3)^(1/4) ~ 1.0746`, `beta <= 2/sqrt 3`, with `5/8 <= beta` |
| `Beta.bhh_bounds`, `Beta.mst_bounds`, `Beta.steiner_bounds` | `Beta/Main` | `5/8 <= beta_T <= 2`, `1/2 <= beta_M <= 1`, `5/16 <= beta_S <= 1` |
| `randMST`, `Steiner.steiner_existence` | `RandMST/Main`, `Steiner/Main` | random MST and Steiner tree have their own constants, `beta_T/2 <= . <= beta_T` |
| `expectedTourLength_ge_beta_sub`, `lowerTail_tourLength` | `Rates` | one-sided rate `E L_n >= beta sqrt n - C`; exponential lower tail |
| `mcdiarmid_two_sided`, `efronStein`, `efronStein_pi` | `Concentration`, `EfronSteinAux`, `McDiarmidGeneral` | McDiarmid, Efron-Stein |
| `nnCost_le`, `nn_ratio_log`; `mstWeight_le_tourLength_le_two_mul` | `NearestNeighbor`, `NNLowerLog`; `MST` | NN tour `<= (ceil(log2 n)+1)/2 * OPT`, ratio `>= (1/8) log n`; `MST <= OPT <= 2 MST` |

The bounds in `Beta*`, `BetaStrip`, `BetaHat` are our own derivations and do not use the ported strip lemma (checked at proof-term level:
`docs/audit/strip_independence_check.lean`, `strip_independence_modcheck.lean`). The older existence theorems still carry the strip-based `beta <= 4`.

## Verification
`lake build BHH`, then `#print axioms BHH.bhh_existence` (also `randMST`, `Steiner.steiner_existence`, `BetaHat.bhh_bounds_hat`,
`Dens.bhh_density_general_unconditional`). Independent kernel checks (`docs/audit/KERNEL_REPLAY.md`):
- core-only replay of all `BHH` constants: passed (3982 constants, 150 modules);
- toolchain `leanchecker` over the exported root (commit 7cfc1c5, all tracks including BetaHat): passed, exit 0.

## Proof strategy (Poisson-free)
1. Strip bound: `n` points in `S` have a tour `<= 4 sqrt n + 4`. 2. Cell inequalities give approximate subadditivity of `E L_n`.
3. NN-distance tails and growth bounds control errors. 4. An almost-subadditive lemma (ACL) gives `E L_n / sqrt n -> beta`.
5. Efron-Stein: `Var L_n <= C`. 6. Chebyshev along `n = k^2` plus monotone sandwich gives a.s. convergence.
7. Densities by step-function approximation; singular part and unbounded support by splitting, coupling and truncation.

## Open items
- The value of `beta`. The exact strip scheme gives `0.9212`; the proved upper bound is `0.946`; the lower bound `5/8` is limited by the second-neighbour argument.
- Two-sided rates (only the one-sided bias and lower tail are proved); the sharp borderline moment condition.
- Upstreaming McDiarmid and Efron-Stein to Mathlib ([MathlibConcentration](https://github.com/enrightjohn/MathlibConcentration)).
- Statement faithfulness was checked by review (`docs/audit/FAITHFULNESS*.md`), not by a formal spec.

## Credits and license
- [`devinokeefe/travelling-salesman-constant-bounds`](https://github.com/devinokeefe/travelling-salesman-constant-bounds) (MIT, (c) 2026 Devin O'Keefe): definitions match theirs; `TourGeomAux_strip.lean`
  is ported from their `tourLength_unitSquare_le` (MIT notice kept in the header). McNelly and `mahdi-jfri` were surveyed; no code copied.
- Mathematics: Beardwood-Halton-Hammersley (1959), Steele (1981/1997), Rosenkrantz-Stearns-Lewis (1977), Pritchard (arXiv cs/0702114).
- John Enright. Apache-2.0 (`LICENSE`, `NOTICE`). Methods: `docs/METHODS.md`.
