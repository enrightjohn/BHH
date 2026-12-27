import BHHLean
open Lean Elab Command

partial def collect (env : Environment) (n : Name) (seen : IO.Ref NameSet) : IO Unit := do
  if (← seen.get).contains n then return
  seen.modify (·.insert n)
  match env.find? n with
  | none => pure ()
  | some ci =>
    let mut cs : Array Name := #[]
    for c in ci.type.getUsedConstants do cs := cs.push c
    if let some v := ci.value? (allowOpaque := true) then
      for c in v.getUsedConstants do cs := cs.push c
    for c in cs do collect env c seen

def check (n : Name) : CommandElabM Unit := do
  let env ← getEnv
  let seen ← IO.mkRef ({} : NameSet)
  collect env n seen
  let s ← seen.get
  let hit := s.toList.filter fun c => c == `BHHLean.euclidTourLength_unitSquare_le_aux || c == `BHHLean.euclidTourLength_unitSquare_le || c == `BHHLean.expectedTourLength_le_strip
  logInfo m!"{n}: strip-dependent = {!hit.isEmpty} {hit}"

elab "#chk " ids:ident* : command => do
  for i in ids do check i.getId
#chk BHHLean.Beta.bhh_bounds BHHLean.Beta.mst_bounds BHHLean.Beta.steiner_bounds BHHLean.Beta.bhh_existence_improved BHHLean.Beta.randMST_improved BHHLean.Beta.steiner_improved BHHLean.Beta.le_two_of_isBHHConstant BHHLean.Beta.half_le_of_isBHHConstant BHHLean.Beta.five_eighths_le_of_tendsto
