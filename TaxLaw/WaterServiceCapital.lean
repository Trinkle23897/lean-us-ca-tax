import TaxLaw.LeaseSpending
namespace TaxLaw.ProtectedLaw
open Lean
open Lender
deriving instance Repr,ToJson,FromJson for PublicIncome,Capital
deriving instance Repr,ToJson for Treatment
def publicBenefit (p : PublicIncome) :=
 if p.accruesToPossessionGovernmentOrSubdivision ||
    (p.publicUtilityOrEssentialFunction && p.accruesToStateSubdivisionOrDC)
 then some p.amount else none
theorem accrual_and_service (p : PublicIncome) (v : Nat) :
 publicBenefit p=some v ↔ v=p.amount ∧ (p.accruesToPossessionGovernmentOrSubdivision ∨
   (p.accruesToStateSubdivisionOrDC ∧ p.publicUtilityOrEssentialFunction)) := by
 simp [publicBenefit];grind

def waterReceipt (x : Capital) :=
 if x.corporation && x.useBps≤10000 then some (exemptCapital x) else none
def Special (x : Capital) : Prop :=
 x.regulatedUtilityRequiredToServePublicWaterOrSewer ∧ x.excludedFromRateBase ∧
 (if x.aidInConstructionExcludingStartOrStopCharges then
  x.waterOrSewerFacilities ∨
   (x.properlyAllocatedTangible1231SameOrLikePropertySpent≥x.received ∧ x.useBps≥8000 ∧
    x.spentByEndOfSecondFollowingTaxYearWithRecords)
  else x.protectiveGovernmentCapital=true)
def CapitalEffect (x : Capital) (v : Treatment) : Prop :=
 x.corporation ∧ x.useBps≤10000 ∧
 ((Special x ∨ (x.capitalApartFromStatutoryBar ∧ ¬x.fromCustomerOrPotentialCustomerAsSuch ∧
   ¬x.governmentalOrCivicOtherThanAsShareholder ∧ ¬x.aidInConstructionExcludingStartOrStopCharges)) → v.exclude=x.received) ∧
 (¬Special x → commonCapital x=false → v.exclude=0) ∧
 (v.propertyBasisZeroAndNoDeductionOrCredit ↔ Special x ∧ x.aidInConstructionExcludingStartOrStopCharges) ∧
 v.minYearsFromNotificationForClaimedConstructionAid=(if x.claimedAsConstructionAid118c1Ai then some 3 else none)
theorem utility_allocation (x : Capital) (v : Treatment) :
 waterReceipt x=some v ↔ CapitalEffect x v := by
 have equ (h : x.useBps≤10000) : utility x=true ↔ Special x := by
   simp [utility,Special,spent,h];grind
 cases v
 simp [waterReceipt,CapitalEffect,exemptCapital,commonCapital]
 grind
inductive Notice118
 | spent | willNotSpend | missedPeriod
 deriving Repr,ToJson,FromJson
structure Challenge118 where
 treatedAmountAsConstructionAid : Bool
 deficiencyAttributableToIt : Bool
 inPrescribedManner : Bool
 notified : Notice118
 firstDayAfterThreeYears : Nat
 attemptedDay : Nat
 deriving Repr,ToJson,FromJson
-- Whether a conflicting statute of limitations is overridden at
-- assessment. Input day is on or after the prescribed notification.
def stillOpen118 (x : Challenge118) :=
 x.treatedAmountAsConstructionAid && x.deficiencyAttributableToIt &&
 x.inPrescribedManner && x.attemptedDay<x.firstDayAfterThreeYears
theorem assessment_floor (x : Challenge118) (v : Bool) :
 some (stillOpen118 x)=some v ↔ (v=true ↔
 x.deficiencyAttributableToIt ∧ x.treatedAmountAsConstructionAid ∧
 x.inPrescribedManner ∧ x.attemptedDay<x.firstDayAfterThreeYears) := by
 simp [stillOpen118,ExclusionLaw.sameAnswer v];grind
def referral118 (indebtedness : Bool) := if indebtedness then "108(e)(6)" else "362"
theorem contribution_reference (p : Bool) (v : String) :
 some (referral118 p)=some v ↔ (p ∧ v="108(e)(6)") ∨ (¬p ∧ v="362") := by
 cases p <;> simp [referral118,eq_comm]
def pipes (rate : Nat) : Capital := ⟨true,false,true,true,true,true,true,true,false,false,50000,50000,rate,true⟩
end TaxLaw.ProtectedLaw
