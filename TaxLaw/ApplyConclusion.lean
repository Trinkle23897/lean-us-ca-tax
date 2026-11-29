import TaxLaw.JointStatements
import TaxLaw.PhraseProof
namespace TaxLaw.JointCondition
open Lean
open Lists (resolved combine)
def preview (p : Proposition) (observed : List (Nat × Bool)) :=
  let e : Facts := ⟨some true,observed.map (fun (i,b) => (i,some b)),none⟩
  match evaluate p e with
  | .read s => some s.consequence
  | _ => none

def implied (link : Conditional.Link) (group : Bool) :=
  match Conditional.infer link .aboutConsequence group with
  | .follows => Claim.trueOnly
  | .ruledOut => .falseOnly
  | .notDetermined => .either

theorem filled_tests (values : List Bool) (q : Bool) :
    combine q (values.map some) = some (resolved q values) := by
  by_cases hit : (!q) ∈ values <;> simp [combine,resolved,hit]

theorem explicit_groups (ys : List Bool) :
    resolved true ys = ys.all id ∧ resolved false ys = ys.any id := by
  apply And.intro <;> apply Bool.eq_iff_iff.mpr
  · simp [Lists.conjunction]
  · simp [Lists.alternatives]

theorem printed_inference (p : Proposition) (xs : List (Nat × Bool))
    (ordered : p.indices.Pairwise (· < ·)) (many : 2 ≤ p.indices.length)
    (same : xs.map Prod.fst = p.indices) :
    preview p xs = some (implied p.form.link (resolved p.allRequired (xs.map Prod.snd))) := by
  have v (k : Conditional.Link) (b : Bool) :
      readValues ((matrix k (some b) none).map Prod.snd) = implied k b := by
    cases k <;> cases b <;> decide
  have a : (xs.map fun (i,b) => (i,some b)).map Prod.fst = p.indices := by
    simpa [List.map_map,Function.comp_def] using same
  have b : (xs.map fun (i,b) => (i,some b)).map Prod.snd = (xs.map Prod.snd).map some := by
    simp [List.map_map,Function.comp_def]
  simp only [preview,evaluate,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,ordered,many,a,
    compute,conclusions,b,filled_tests,↓reduceIte,and_self,v]

-- Apply the economic theorem only if its direction, COMPLETE printed
-- consequence, quantifier and ordered operands reduce to the recorded
-- proposition. The kernel sees the re-expressed type and original proof.
open Meta Elab Term in
elab "as_directed " lemma:ident " [" names:ident,* "]" : term => do
  let info ← getConstInfo (← realizeGlobalConstNoOverloadWithInfo lemma)
  unless info.isTheorem do throwError "Expected an application theorem"
  let terms ← names.getElems.mapM fun n => do return ← realizeGlobalConstNoOverloadWithInfo n
  let newType ← transform info.type (post := fun e => do
    if !(e.isAppOfArity ``preview 2) then return .done e
    let args := e.getAppArgs
    for n in terms do
      let p := Lean.mkConst n
      if ← isDefEq p args[0]! then
        return .done (mkApp2 (mkConst ``preview) p args[1]!)
    throwError "Different consequence, connective, quantifier or operand positions")
  unless newType != info.type && terms.all newType.getUsedConstants.contains do
    throwError "Unbound application of a statutory list"
  return newType
end TaxLaw.JointCondition
