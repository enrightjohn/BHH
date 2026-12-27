/-
Independent kernel replay of all BHHLean.* declarations.
Imports ONLY Lean core (`Lean`, `Lean.Replay`); Mathlib is loaded as .olean data at runtime.
Run from repo root:  lake env lean --run docs/proofs/replay/Replay.lean
-/
import Lean
import Lean.Replay
open Lean

def roots : List Name := [`BHHLean, `BHHLean.Main, `BHHLean.Dim.Main, `BHHLean.Dens.Final,
  `BHHLean.RandMST.Main, `BHHLean.Steiner.Main, `BHHLean.Concentration, `BHHLean.NearestNeighbor,
  `BHHLean.DimDens.Final, `BHHLean.ClarkEvans.Main]

def headline : List Name := [`BHHLean.bhh_existence, `BHHLean.Dim.bhh_existence_dim,
  `BHHLean.Dens.bhh_density_unconditional, `BHHLean.randMST, `BHHLean.Steiner.steiner_existence]

def isBHH (n : Name) : Bool := n.getRoot == `BHHLean

/-- Own transitive axiom collector over the replayed environment. -/
def axiomsOf (env : Environment) (c : Name) : Array Name := Id.run do
  let mut seen : NameSet := {}
  let mut todo := #[c]
  let mut axs : Array Name := #[]
  while todo.size > 0 do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    match env.find? n with
    | none => pure ()
    | some ci =>
      if let .axiomInfo _ := ci then axs := axs.push n
      todo := todo ++ ci.getUsedConstantsAsSet.toArray
  return axs.qsort Name.lt

def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let t0 ← IO.monoMsNow
  let full ← importModules (roots.toArray.map ({ module := · })) {} (loadExts := false)
  let mods := full.header.moduleNames
  let data := full.header.moduleData
  let mut baseMods : Array Name := #[]
  let mut newConsts : Std.HashMap Name ConstantInfo := {}
  let mut nMods := 0
  for i in [0:mods.size] do
    if isBHH mods[i]! then
      nMods := nMods + 1
      for ci in data[i]!.constants do
        newConsts := newConsts.insert ci.name ci
    else baseMods := baseMods.push mods[i]!
  IO.println s!"modules total {mods.size}, BHHLean modules {nMods}, base modules {baseMods.size}"
  IO.println s!"BHHLean constants to replay: {newConsts.size}"
  let base ← importModules (baseMods.map ({ module := · })) {} (loadExts := false)
  IO.println s!"base env loaded ({(← IO.monoMsNow) - t0} ms); replaying..."
  let kenv ← try base.toKernelEnv.replay newConsts catch e =>
    IO.println s!"REPLAY FAILED: {e}"; return 1
  let env := Environment.ofKernelEnv kenv
  IO.println s!"REPLAY OK: {newConsts.size} constants (unsafe/partial skipped by replay) in {(← IO.monoMsNow) - t0} ms"
  for h in headline do
    let some ci := env.find? h | IO.println s!"{h}: NOT FOUND"; continue
    let ax := axiomsOf env h
    IO.println s!"{h} replayed OK ({if ci.isTheorem then "theorem" else "def"}); axioms: {ax.toList}"
  return 0
