# The Beardwood–Halton–Hammersley theorem: an explainer

## The question

Drop `n` points uniformly at random in a unit square, and let `L_n` be the length of the shortest closed tour through all of them (the travelling salesman problem). How does `L_n` grow with `n`?

More points means a longer tour, but the points also get closer together. The two effects balance, and `L_n` grows like `√n`.

![a random tour](tour_example.png)

## The theorem

There is a constant `β` such that

    L_n / √n  →  β      (almost surely, and in mean square)

So for large `n` the shortest tour has length about `β√n`, with relative fluctuations that vanish. The theorem is from Beardwood, Halton and Hammersley (1959), with later proofs by Steele (1981, 1997). Nobody knows the exact value of `β`.

This repository formalizes the existence of the limit in Lean 4 with Mathlib. To our knowledge it is the first Lean proof that the limit exists. Earlier Lean work found bounds on the constant and assumed the limit.

## Pictures

Each frame is a fresh random instance. The orange band is the range for `β` proved in this repository, `5/8 ≤ β ≤ 0.946` (`BetaHat.bhh_bounds_hat`).

![tours growing with n](tours_grow.gif)

Averaging 30 instances per `n`: `L_n/√n` falls inside the band and flattens (left). The standard deviation of `L_n` itself stays roughly constant as `n` grows (right).

![convergence](convergence.png)

The tours come from nearest-neighbour plus 2-opt, a heuristic, so they are somewhat longer than the shortest tour, and small `n` has boundary effects. The plots illustrate the theorem and do not estimate `β`.

## What is proved (Lean names)

| Statement | Lean |
|---|---|
| `L_n/√n → β` a.s. and in `L²`, uniform on the square | `bhh_existence` (`BHH/Main.lean`) |
| the same in dimension `d`, normalised by `n^((d-1)/d)` | `Dim.bhh_existence_dim` |
| non-uniform points with density `f`: the limit is `β ∫ √f` | `Dens.bhh_density_unconditional` |
| `5/8 ≤ β ≤ 0.946` | `BetaHat.bhh_bounds_hat` |

`IsBHHConstant β` (in `BHH/Defs.lean`) is the definition of "`β` is the BHH constant". The full results table is in the [top-level README](../../README.md), and a reading guide is in [GUIDE.md](../GUIDE.md).

## Proof outline

1. Strip bound. Sweeping through `n` points strip by strip gives a tour of length at most `4√n + 4`.
2. Cell inequalities. Cutting the square into cells shows `E L_n` is almost subadditive: tours of the pieces glue into a tour of the whole, with a small error.
3. An almost-subadditive sequence converges, so `E L_n / √n → β`.
4. Concentration. Resampling one point only disturbs the tour near that point, and nearest-neighbour distance bounds control how much. The Efron–Stein inequality then gives `Var L_n ≤ C`, a bound that does not grow with `n` (the flat curve in the right panel above). See the [McDiarmid and Efron–Stein explainer](https://github.com/enrightjohn/MathlibConcentration/tree/main/docs/mcdiarmid).
5. Chebyshev along `n = k²`, plus monotonicity, upgrades convergence of the mean to almost-sure convergence of `L_n/√n`.

Extensions to dimension `d`, to densities, and to unbounded support follow by approximating and splitting. They are described in the top-level README.

`python3 -I make_figures.py` regenerates the figures.
