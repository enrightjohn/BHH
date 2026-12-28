# Kernel replay

## Method
`lean4checker` is not installed, so `docs/proofs/replay/Replay.lean` re-checks the development using only Lean core (`import Lean`, `import Lean.Replay`; no Mathlib import, no external code).

1. `importModules` loads the .olean files of the roots (`BHH`, `Main`, `Dim.Main`, `Dens.Final`, `RandMST.Main`, `Steiner.Main`, ...). That is 11654 modules, of which 113 are `BHH.*`. This covers all 112 `.lean` files plus the `BHH` root.
2. The constants of the 113 `BHH.*` modules are split from the rest. The other 11541 modules (Lean, Std, Batteries, Mathlib, ...) are loaded as the trusted base environment.
3. `Kernel.Environment.replay` (Lean core `Lean/Replay.lean`, the same routine `leanchecker` uses) sends every `BHH.*` constant to the kernel again. The kernel re-checks each one and verifies the inductive, constructor and recursor data.
4. Axioms of the headline theorems are collected by a transitive walk over the replayed environment.

The Mathlib and Lean base is trusted, not re-checked. The replay is of the BHH declarations only. `replay` skips `unsafe` and `partial` constants by design.

## Reproduce
```
cd BHH && lake env lean --run docs/proofs/replay/Replay.lean
```
The toolchain also ships `leanchecker`, but it only consumes `leanexport` output, so the custom driver is used.

## Result (2026-12-27, Lean v4.38.0-rc2)
REPLAY OK: 2726 constants from 113 BHH modules were re-checked by the kernel. The run took about 19 s for the replay and 13 s to load the base, 30 s wall in total.

| Theorem | Axioms |
|---|---|
| `BHH.bhh_existence` | propext, Classical.choice, Quot.sound |
| `BHH.Dim.bhh_existence_dim` | same |
| `BHH.Dens.bhh_density_unconditional` | same |
| `BHH.randMST` | same |
| `BHH.Steiner.steiner_existence` | same |

No `sorryAx` and no extra axioms.

## leanchecker (toolchain-bundled), 2026-12-27
`lake env leanexport BHH > f.export; lake env leanchecker --silent --from-export f.export` passed (exit 0) on the root module, which then imported every track proved at that time (uniform, dimension d, densities, D3(a) singular part, RandMST, Steiner, Rates). About 3 min export + 13 min check, ~6.8 GB export file. The D3(b) unbounded-support modules were not yet in this run.

Final run on commit d9607bf (all tracks including D3(a), D3(b), Rates, Steiner, RandMST): passed, exit 0.

Re-run on the final commit (127 BHH modules, all tracks): REPLAY OK, 3115 constants, ~24 s replay; headline theorems (`bhh_existence`, `Dim.bhh_existence_dim`, `Dens.bhh_density_unconditional`, `randMST`, `Steiner.steiner_existence`) replayed with only propext, Classical.choice, Quot.sound.

Re-run after the Beta batch (133 BHH modules): REPLAY OK, 3267 constants, ~21 s.

Re-run after the strip-expectation batch (142 BHH modules): REPLAY OK, 3758 constants, ~26 s.

Final leanchecker run on commit 2f5fffd (all tracks incl. Beta, BetaStrip): passed, exit 0.

Re-run after the BetaHat (F5) batch (150 BHH modules): REPLAY OK, 3982 constants, ~23 s. leanchecker not yet re-run on this commit.

Final leanchecker run on commit 7cfc1c5 (project renamed to BHH; all tracks incl. BetaStrip, BetaHat): passed, exit 0. Core replay on the same commit: REPLAY OK, 3982 constants, 150 modules.
