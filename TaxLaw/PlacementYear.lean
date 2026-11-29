import TaxLaw.InterestRedeemed
namespace TaxLaw.ExclusionLaw
open Lean
open PersonalCredit
-- Classification is domestic if this child is a U.S. citizen
-- or resident at the applicable determination date.
structure AttemptYear where
 domestic : Bool
 paidOrIncurred : Nat
 finalYear : Option Nat
 deriving Repr,ToJson,FromJson
def deductibleAdoption (x : AttemptYear) := claimYear x.domestic x.finalYear x.paidOrIncurred
theorem times_credit (x : AttemptYear) (v : Nat) :
 deductibleAdoption x=some v ↔
 (x.domestic ∧ (if ∃ y, x.finalYear=some y ∧ y≤x.paidOrIncurred
    then v=x.paidOrIncurred else v=x.paidOrIncurred+1)) ∨
 (x.domestic=false ∧ ∃ y, x.finalYear=some y ∧ v=max y x.paidOrIncurred) := by
 cases k : x.finalYear <;> cases d : x.domestic <;> simp [deductibleAdoption,claimYear,d,k,Nat.max_comm] <;> grind

structure PlacementConditions where
 ageWhenPaid : Nat
 incapableOfSelfCare : Bool
 residentialMarriageTest21e234Satisfied : Bool
 allKnownNameAgeAndIdentification : Bool
 alternativeRequiredBySecretary : Bool
 furnishedAlternative : Bool
 findings : Norms.Finding
 deriving Repr,ToJson,FromJson
def recognition (includeTribal : Bool) (x : PlacementConditions) :=
 (Norms.eligibleChild23 x.ageWhenPaid x.incapableOfSelfCare,
 x.residentialMarriageTest21e234Satisfied && Norms.identifiedAdoption x.allKnownNameAgeAndIdentification
    x.alternativeRequiredBySecretary x.furnishedAlternative, Norms.assistanceNeeded x.findings includeTribal)
theorem status_and_needs (tribal : Bool) (x : PlacementConditions) (v : Bool × Bool × Bool) :
 some (recognition tribal x)=some v ↔
 (v.1=true ↔ x.incapableOfSelfCare ∨ x.ageWhenPaid≤17) ∧
 (v.2.1=true ↔ x.residentialMarriageTest21e234Satisfied ∧
    (x.alternativeRequiredBySecretary → x.furnishedAlternative=true) ∧
    (x.alternativeRequiredBySecretary=false → x.allKnownNameAgeAndIdentification=true)) ∧
 (v.2.2=true ↔ x.findings.citizenOrResident ∧ x.findings.cannotOrShouldNotReturnHome ∧
      x.findings.specificFactorPreventsPlacementWithoutAssistance ∧
      (x.findings.agency=.state ∨ (tribal ∧ x.findings.agency=.indianTribe))) := by
 rcases v with ⟨b,c,d⟩
 cases h : x.alternativeRequiredBySecretary <;>
   simp [recognition,Norms.identifiedAdoption,Norms.eligibleChild23,Norms.assistanceNeeded,
         Norms.agencyAccepted,h,sameAnswer b,sameAnswer c,sameAnswer d] <;> grind
def tribalFinding : PlacementConditions :=
 ⟨17,false,true,true,false,false,⟨.indianTribe,true,true,true⟩⟩

-- §23(i) covers distinct unmarried claimants for one child.
def pooled (unmarriedAndSameChild : Bool × Bool) :=
 (Mandate.prescribe,unmarriedAndSameChild.1 && unmarriedAndSameChild.2)
theorem claimant_limits (p : Bool × Bool) (v : Mandate × Bool) :
 some (pooled p)=some v ↔ v.1=.prescribe ∧ (v.2=true ↔ p.1 ∧ p.2) := by
 cases v;simp [pooled];grind
end TaxLaw.ExclusionLaw
