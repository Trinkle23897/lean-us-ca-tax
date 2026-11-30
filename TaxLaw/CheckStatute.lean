import Lean
import TaxLaw.DecideSection

namespace TaxLaw.SectionRule
open Lean Elab Meta Command
open Whole

theorem reproduced {registry : Registry} {d : Draft} {k : Evidence.Anchor}
    {year : Nat} {x : d.spec.Case} (finding : Finding registry d k year x)
    (branch : Branch) (effect : d.spec.Effect)
    (test : finding.branch = branch) (value : finding.effect = effect) :
    forVersion registry d k year ∧ premise d x branch ∧
    consequence d x branch = effect ∧ d.evaluate x = effect := by
  obtain ⟨reason, prescribed⟩ := (accepted_result finding branch effect).mp ⟨test,value⟩
  exact ⟨finding.registered, reason, prescribed, finding.agrees.trans value⟩

/-- A closed example is a Lean term submitted in a Lean source file.
    Reduction proposes the branch and effect. Kernel conversion of the
    two reflexivity proofs ties those values to the original registered
    function. Input, version, premises and result are in the new theorem. -/
elab "tax_case " name:ident key:str " := " facts:term : command => do
  let newName := (← getCurrNamespace) ++ name.getId
  let decision := Name.str (Name.mkSimple "ClauseChecks" ++ .mkSimple "run") key.getString
  unless (← getEnv).contains decision do
    throwErrorAt key "Missing version. Import ClauseChecks and use the full version key."
  liftTermElabM do
    let fn := mkConst decision
    let ty ← whnf (← inferType fn)
    let expected ← withTransparency .all (whnf ty.bindingDomain!)
    let input ← Term.elabTermEnsuringType facts (some expected)
    Term.synthesizeSyntheticMVarsNoPostponing
    let input ← instantiateMVars input
    if input.hasMVar || input.hasFVar || input.hasSorry then
      throwErrorAt facts "Provide complete, closed facts."
    let v := mkApp fn input
    let recorded ← whnf (← inferType v)
    unless recorded.isAppOfArity ``Finding 5 do
      throwErrorAt key "No registered decision for these facts."
    let b := mkProj ``Finding 1 v
    let y := mkProj ``Finding 2 v
    let tag ← withTransparency .all (whnf b)
    unless tag.isConst do throwErrorAt facts "The branch did not reduce."
    let value ← withTransparency .all (reduce y)
    let args := recorded.getAppArgs ++ #[v,tag,value,← mkEqRefl b,← mkEqRefl y]
    let pf := mkAppN (mkConst ``reproduced) args
    let statement ← inferType pf
    addDecl (.thmDecl {name := newName, type := statement, value := pf, levelParams := []})
    logInfo m!"{newName} · {key.getString} · {tag} · {value}"

end TaxLaw.SectionRule
