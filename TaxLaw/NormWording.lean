import TaxLaw.PrescribedEffect
import Lean
namespace TaxLaw.Norms
open Lean
-- The elaborator only packs characters. The kernel checks that
-- they yield the identified expression and reconstruct the source.
theorem contiguous (xs : List (List Char)) :
    String.ofList xs.flatten = String.join (xs.map String.ofList) := by
  induction xs with
  | nil => rfl
  | cons h t ih => simp only [List.flatten_cons,List.map_cons,String.ofList_append,String.join_cons,ih]
elab "read_parts " "[" xs:str,* "]" : tactic => do
  let pieces := xs.getElems.toList.map (fun x => x.getString.toList)
  Elab.Tactic.closeMainGoal `read_parts (mkApp (mkConst ``contiguous) (toExpr pieces))

theorem printed_words (q : List Char) (s t : Char) (ss tt : List Char)
    (g : Guard) (n : SubjectLead) (c : Cue)
    (len : ((g == .plain) == q.isEmpty) = true) (admissible : (force n c).isSome) :
    Rule.valid ⟨g,String.ofList q,n,String.ofList (s::ss),c,String.ofList (t::tt)⟩ = true := by
  have test (x : List Char) : (String.ofList x).isEmpty = x.isEmpty := by
    cases x <;> simp [String.isEmpty_iff,String.ofList_eq_empty_iff]
  simp [Rule.valid,test,len,admissible]

-- Use reflectable nonempty strings without re-evaluating UTF8
-- encoding in the kernel to calculate lengths.
elab "present_parts " qt:str subj:str obj:str grd:ident lead:ident word:ident : tactic => do
  let a::xs := subj.getString.toList | throwError "Missing subject"
  let b::ys := obj.getString.toList | throwError "Missing target"
  let args := #[toExpr qt.getString.toList,toExpr a,toExpr b,toExpr xs,toExpr ys,
    mkConst (``Guard ++ grd.getId),mkConst (``SubjectLead ++ lead.getId),mkConst (``Cue ++ word.getId),
    ←Meta.mkEqRefl (toExpr true),←Meta.mkEqRefl (toExpr true)]
  Elab.Tactic.closeMainGoal `present_parts (mkAppN (mkConst ``printed_words) args)
open Meta Elab Tactic in
elab "check_words" : tactic => do
  let type ← instantiateMVars (← getMainTarget)
  let lhs := type.appFn!.appArg!
  unless lhs.isAppOfArity ``Rule.valid 1 do throwError "Expected the validity of a rule"
  let r := (← whnf lhs.appArg!).getAppArgs
  let .lit (.strVal q) := r[1]! | throwError "Unprinted scope"
  let .lit (.strVal s) := r[3]! | throwError "Unprinted subject"
  let .lit (.strVal t) := r[5]! | throwError "Unprinted predicate"
  let a::ss := s.toList | throwError "Missing subject"
  let b::tt := t.toList | throwError "Missing predicate"
  let args := #[toExpr q.toList,toExpr a,toExpr b,toExpr ss,toExpr tt,r[0]!,r[2]!,r[4]!,
    ←mkEqRefl (toExpr true),←mkEqRefl (toExpr true)]
  closeMainGoal `check_words (mkAppN (mkConst ``printed_words) args)
end TaxLaw.Norms
