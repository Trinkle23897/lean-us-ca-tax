import TaxLaw.ACombinedUnit
namespace TaxLaw.ConstructionLaw
open Lean
inductive AgencyAction where
 | regulations | ruleOrGuidelineOrProcedure | standardCriterionDeterminationNotice | unrelated
 deriving Repr,ToJson,FromJson,DecidableEq
structure Rulemaking where
 issuedUnderThisSectionByFTB : Bool
 necessaryOrAppropriate : Bool
 action : AgencyAction
 deriving Repr,ToJson,FromJson
/-- No Chapter 3.5 exception here solely for calling a document a
    regulation. It needs to qualify as an enumerated type. -/
def administration (electionAct : Bool) (q : Rulemaking) : Bool × Bool :=
 let authorized := electionAct && q.action == .regulations && q.necessaryOrAppropriate
 let waived := q.action == .ruleOrGuidelineOrProcedure ||
    (!electionAct && q.action == .standardCriterionDeterminationNotice)
 (q.issuedUnderThisSectionByFTB && authorized, q.issuedUnderThisSectionByFTB && waived)
theorem act_specific (electionAct : Bool) (q : Rulemaking) (v : Bool × Bool) :
    some (administration electionAct q)=some v ↔
    (v.1=true ↔ q.issuedUnderThisSectionByFTB ∧ electionAct ∧
        q.action=.regulations ∧ q.necessaryOrAppropriate) ∧
    (v.2=true ↔ q.issuedUnderThisSectionByFTB ∧
        (q.action=.ruleOrGuidelineOrProcedure ∨
          (¬electionAct ∧ q.action=.standardCriterionDeterminationNotice))) := by
   cases v;unfold administration;grind

inductive TaxKind where
 | ch2 | ch3 | unrelated23731 | s23802 | recapture24667e1f2
 | lp17935 | llc17941 | llp17948 | amtCh2_5 | builtIn23809 | passive23811 | unlisted
 deriving Repr,DecidableEq,ToJson,FromJson
inductive UseOfTax where
 | ch2Art5 | ch4Art3 | ch4Art6 | ch7 | s18601 | s19001 | s19005 | other
 deriving Repr,DecidableEq,ToJson,FromJson
/-- Includes is open-ended. Unlisted categories are undetermined. -/
def includedTax (x : TaxKind × UseOfTax) : Option Bool :=
 match x.1 with
 | .recapture24667e1f2 => some false
 | .unlisted => none
 | .ch2 | .ch3 | .unrelated23731 | .s23802 => some true
 | _ => if x.2 ≠ .other then some true else none
theorem enlarged_base (x : TaxKind × UseOfTax) (v : Bool) :
   includedTax x=some v ↔
   (v=true ∧ (x.1 ∈ [.ch2,.ch3,.unrelated23731,.s23802] ∨
    (x.2≠.other ∧ x.1 ∈ [.lp17935,.llc17941,.llp17948,.amtCh2_5,.builtIn23809,.passive23811]))) ∨
   (v=false ∧ x.1=.recapture24667e1f2) := by
   rcases x with ⟨a,b⟩;cases a <;> simp [includedTax,eq_comm,and_comm]
end TaxLaw.ConstructionLaw
