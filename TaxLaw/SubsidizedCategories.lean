import TaxLaw.EarlierAllocations
namespace TaxLaw.FinancingLaw
open Lean
open Incentives
structure EligibilityCA where
 inService : Nat
 initialAllocation : Nat
 qualifiedBuilding : Bool
 newBuilding : Bool
 federallySubsidized : Bool
 receivesAdditional : Bool
 receivesOrdinary : Bool
 existingAtRisk : Bool
 farmUnder50199_7h2 : Bool
 olderLowAppraisalEligible : Bool
 receivesOlderAllowance : Bool
 deriving Repr,ToJson,FromJson
def candidateCA (x : EligibilityCA) : Plan → Bool
 | .newUnsubsidized .. => x.initialAllocation≥1990 && x.newBuilding && !x.federallySubsidized
 | .ordinarySubsidizedOrAtRisk .. => x.initialAllocation≥1990 && x.receivesOrdinary &&
    ((x.newBuilding && x.federallySubsidized) || (!x.newBuilding && x.existingAtRisk))
 | .additionalSubsidized => x.newBuilding && x.federallySubsidized && x.receivesAdditional && !x.receivesOlderAllowance
 | .farmworker => x.initialAllocation≥2018 && x.farmUnder50199_7h2 && x.federallySubsidized
 | .olderSpecial => x.olderLowAppraisalEligible
-- Select the validly awarded category and verify its gates.
-- The 1987 rule is present only in §§17058 and 23610.5.
def validateAward (arg : Bool × Bool) (q : EligibilityCA × Plan) : Option (List Nat) :=
 if !q.1.qualifiedBuilding then none else
 if !arg.2 && q.1.inService==1987 then some [900,900,900,300]
 else if candidateCA q.1 q.2 then firstAndResidual arg.1 q.2 else none
theorem classification_and_rates (arg : Bool × Bool) (x : EligibilityCA × Plan) (v : List Nat) :
 validateAward arg x=some v ↔ x.1.qualifiedBuilding ∧
 (if ¬arg.2 ∧ x.1.inService=1987 then v=[900,900,900,300]
 else candidateCA x.1 x.2 ∧ (validOld x.2 ∨ arg.1) ∧ v=rates arg.1 x.2 ∧ v.length=4 ∧ v.sum=aggregateBps x.2) := by
 have g:=aggregate_fixed arg.1 x.2 v
 simp [validateAward];grind
theorem no_additional_if_old (x : EligibilityCA) (k : x.receivesOlderAllowance) :
 candidateCA x .additionalSubsidized=false := by simp [candidateCA,k]
def exampleAward : EligibilityCA × Plan :=
 (⟨2025,2025,true,true,true,false,true,false,false,false,false⟩,.ordinarySubsidizedOrAtRisk 403 402 401)
end TaxLaw.FinancingLaw
