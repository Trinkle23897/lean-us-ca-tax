import California
import Lean

/-! Check definitions too. A Page, Segment or Clause contains its own
    proof. Checking only theorem declarations would miss such proofs. -/
open Lean in
run_cmd do
  let env ← getEnv
  let mut axioms : Std.HashSet Name := {}
  let mut declared : Array String := #[]
  let mut californiaTheorems := 0
  let mut federalTheorems := 0
  let mut checked := 0
  for (n, d) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let moduleName := env.header.moduleNames[idx.toNat]!
    let state := Name.isPrefixOf `California moduleName
    unless state || Name.isPrefixOf `TaxCode moduleName || Name.isPrefixOf `LegalProofs moduleName do continue
    for ax in ← collectAxioms n do
      unless [``Classical.choice, ``Quot.sound, ``propext].contains ax do
        throwError "{n} depends on unexpected axiom {ax}"
      axioms := axioms.insert ax
    checked := checked + 1
    if d.isTheorem then
      if state then californiaTheorems := californiaTheorems + 1
      else federalTheorems := federalTheorems + 1
    if state && (d.isTheorem || d.isDefinition) then declared := declared.push n.toString
  let audit := Json.mkObj [
      ("axioms", toJson (axioms.toList.map toString)), ("declarations", toJson checked),
      ("california_theorems_including_generated", toJson californiaTheorems),
      ("imported_federal_theorems_including_generated", toJson federalTheorems),
      ("names", toJson declared)]
  logInfo m!"{audit.compress}"
