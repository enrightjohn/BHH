# The Beardwood–Halton–Hammersley theorem, in plain English

## The question

Drop `n` points uniformly at random in a unit square, and let `L_n` be the length of the shortest closed tour through all of them (the travelling salesman problem). How does `L_n` grow with `n`?

More points means a longer tour, but the points also get closer together. The two effects balance, and `L_n` grows like `√n`.

![a random tour](tour_example.png)

## The theorem

There is a constant `β` such that

    L_n / √n  →  β      (almost surely, and in mean square)

That is: for large `n`, the shortest tour has length about `β√n`, and the randomness washes out. The theorem is from Beardwood, Halton and Hammersley (1959), with later proofs by Steele (1981, 1997). Nobody knows the exact value of `β`.

This repository formalizes the existence of the limit in Lean 4 with Mathlib. To our knowledge it is the first Lean proof that the limit exists. Earlier Lean work found bounds on the constant and assumed the limit.

## Pictures

Each frame is a fresh random instance. The orange band is the range for `β` proved in this repository, `5/8 ≤ β ≤ 0.946` (`BetaHat.bhh_bounds_hat`).

![tours growing with n](tours_grow.gif)

Averaging 30 instances per `n`: `L_n/√n` settles inside the band (left). The spread of `L_n` itself stays roughly flat as `n` grows, instead of growing with `n` (right).

![convergence](convergence.png)

Caveat: the tours are found with nearest-neighbour plus 2-opt, a heuristic. They are somewhat longer than the true shortest tour, and small `n` has boundary effects. The plots illustrate the theorem. They don't measure `β`.

## What is proved (Lean names)

| Statement | Lean |
|---|---|
| `L_n/√n → β` a.s. and in `L²`, uniform on the square | `bhh_existence` (`BHH/Main.lean`) |
| the same in dimension `d`, normalised by `n^((d-1)/d)` | `Dim.bhh_existence_dim` |
| non-uniform points with density `f`: the limit is `β ∫ √f` | `Dens.bhh_density_unconditional` |
| `5/8 ≤ β ≤ 0.946` | `BetaHat.bhh_bounds_hat` |

`IsBHHConstant β` (in `BHH/Defs.lean`) is the definition of "`β` is the BHH constant". The full results table is in the [top-level README](../../README.md), and a reading guide is in [GUIDE.md](../GUIDE.md).

## Why the proof works, in five steps

1. **A tour always exists that isn't too long.** Sweep through `n` points strip by strip, like mowing a lawn: length at most `4√n + 4`.
2. **Cutting the square into cells** shows `E L_n` is *almost subadditive*: tours of the pieces glue into a tour of the whole, with a small error.
3. **An almost-subadditive sequence converges.** So `E L_n / √n → β`.
4. **`L_n` barely fluctuates.** Resampling one point only disturbs the tour near that point, and nearest-neighbour distance bounds control how much. The Efron–Stein inequality then gives `Var L_n ≤ C`, a bound that doesn't grow with `n`. That is the flat curve in the right panel above. (This is where [Efron–Stein and McDiarmid](https://github.com/enrightjohn/MathlibConcentration/tree/main/docs/mcdiarmid) come in.)
5. **Chebyshev along `n = k²`, plus monotonicity,** upgrades "the mean converges" to "`L_n/√n` converges almost surely".

Extensions to dimension `d`, to densities, and to unbounded support follow by approximating and splitting. They are described in the top-level README.

`python3 -I make_figures.py` regenerates the figures.
