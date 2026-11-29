import TaxLaw.PrintedEffect
import TaxLaw.NormWording
import Lean

namespace TaxLaw.Quoted
open Lean

-- Reducing string concatenation directly in the kernel repeatedly
-- expands UTF-8 encoding. Compose the characters once and reuse the
-- proved homomorphism. The elaborator only supplies proof arguments.
theorem joined (a b c : List Char) :
    String.ofList (a++b++c) = String.ofList a ++ String.ofList b ++ String.ofList c := by
  simp only [String.ofList_append]

theorem joined_definition (name verb criterion : List Char) :
    String.ofList (['“']++name++['”',' ']++verb++[' ']++criterion++['.']) =
      "“" ++ String.ofList name ++ "” " ++ String.ofList verb ++ " " ++ String.ofList criterion ++ "." := by
  simp only [String.ofList_append]

theorem populated (a b : Char) (x y : List Char) :
    (!(String.ofList (a::x)).isEmpty && !(String.ofList (b::y)).isEmpty) = true := by
  have q (c : Char) (l : List Char) : ¬ (String.ofList (c::l)).isEmpty := by
    simp [String.isEmpty_iff, String.ofList_eq_empty_iff]
  simp only [Bool.and_eq_true,Bool.not_eq_true']
  exact ⟨Bool.eq_false_iff.mpr (q a x),Bool.eq_false_iff.mpr (q b y)⟩

elab "both_present" a:str b:str : tactic => do
  let c::ds := a.getString.toList | throwError "Missing term"
  let e::fs := b.getString.toList | throwError "Missing criterion"
  let args := #[toExpr c,toExpr e,toExpr ds,toExpr fs]
  Elab.Tactic.closeMainGoal `both_present (mkAppN (mkConst ``populated) args)

elab "join_source" a:str b:str c:str : tactic => do
  let parts := #[a,b,c].map (fun s => toExpr s.getString.toList)
  Elab.Tactic.closeMainGoal `join_source (mkAppN (mkConst ``joined) parts)

elab "join_if" a:str b:str c:str : tactic => do
  let parts := #[a,b,c].map (fun s => toExpr s.getString.toList)
  Elab.Tactic.closeMainGoal `join_if (mkAppN (mkConst ``Conditional.lead_join) parts)

elab "join_definition" a:str b:str c:str : tactic => do
  let parts := #[a,b,c].map (fun s => toExpr s.getString.toList)
  Elab.Tactic.closeMainGoal `join_definition (mkAppN (mkConst ``joined_definition) parts)

-- Bind every local test in a worksheet theorem to its printed
-- occurrence. The elaborator emits a type, never an axiom.
def Mark.apply (m : Mark) (g : Option Bool) (x : Facts) := interpret m.piece g x

open Meta Elab Term in
elab "as_quoted " rule:ident " [" names:ident,* "]" : term => do
  let info ← getConstInfo (← realizeGlobalConstNoOverloadWithInfo rule)
  unless info.isTheorem do throwError "Expected a worksheet theorem"
  let markers ← names.getElems.mapM fun n => do return ← realizeGlobalConstNoOverloadWithInfo n
  let changed ← transform info.type (post := fun e => do
    if !(e.isAppOfArity ``interpret 3) then return .done e
    let args := e.getAppArgs
    for n in markers do
      let m := Lean.mkConst n
      let p := mkApp (mkConst ``Surface.piece) (mkApp (mkConst ``Mark.toSurface) m)
      if ← isDefEq p args[0]! then
        return .done (mkApp3 (mkConst ``Mark.apply) m args[1]! args[2]!)
    throwError "No matching printed rate, precision or comparison")
  let seen := changed.getUsedConstants
  unless changed != info.type && !seen.contains ``interpret &&
      markers.all seen.contains do throwError "An unmatched computation or source"
  return changed

end TaxLaw.Quoted
