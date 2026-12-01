import TaxLaw.CheckCaliforniaDeficiencyService

namespace TaxLaw.CheckCalifornia.Recent
open Lean StatutoryCheck

open California (Date)
open Procedure (months)

structure SpaceProperty where
  january1LienYear : Nat
  primaryBusinessSpaceFlight : Bool
  designedForSuborbitalOrbitalOrInterplanetaryFlight : Bool
  intendedForLaunch : Bool
  tangibleObjectOrComponentHasCapacityNowOrUponCompletion : Bool
  fuelUnusableInOrdinaryCars : Bool
  producedSoldAndUsedExclusivelyForSpaceFlight : Bool
  deriving Repr, ToJson, FromJson


def spacePropertyRun (x : SpaceProperty) : Outcome Bool :=
  ordinaryWhen (x.january1LienYear ≥ 2014 && x.january1LienYear ≤ 2029)
    (x.primaryBusinessSpaceFlight && x.designedForSuborbitalOrbitalOrInterplanetaryFlight &&
      x.intendedForLaunch && (x.tangibleObjectOrComponentHasCapacityNowOrUponCompletion ||
        (x.fuelUnusableInOrdinaryCars && x.producedSoldAndUsedExclusivelyForSpaceFlight)))

def spacePropertyLaw (x : SpaceProperty) : Outcome Bool → Prop :=
  effectLaw (2013 < x.january1LienYear ∧ x.january1LienYear < 2030)
    fun v => v ↔ (x.producedSoldAndUsedExclusivelyForSpaceFlight ∧ x.fuelUnusableInOrdinaryCars ∨
      x.tangibleObjectOrComponentHasCapacityNowOrUponCompletion) ∧
      x.intendedForLaunch ∧ x.designedForSuborbitalOrbitalOrInterplanetaryFlight ∧ x.primaryBusinessSpaceFlight

theorem spaceProperty_agrees (x : SpaceProperty) (y : Outcome Bool) :
    spacePropertyRun x = y ↔ spacePropertyLaw x y := by
  apply effect_agrees
  · simp; grind
  · intro v; rw [bool_equivalence]; simp; grind

def spaceProperty : Rule := rule spacePropertyLaw spacePropertyRun spaceProperty_agrees ⟨2025,true,true,true,true,false,false⟩


structure AffordableDeed where
  nonprofit501c3Received214_15ForLowIncomeNoInterestProgram : Bool
  ownerOccupiedAt50052_5AffordableCost : Bool
  restrictedYears : Nat
  enforcementDeedForNonprofitValuelessUnlessBreach : Bool
  localHousingAuthorityOrEquivalentExists : Bool
  thatAuthorityFoundRestrictionsServePublicPurpose : Bool
  cityAttorneyOrCountyCounselSoFound : Bool
  recordedAndGivenToAssessor : Bool
  deriving Repr, ToJson, FromJson


def deedPresumptionRun (x : AffordableDeed) : Outcome Bool :=
  ordinaryWhen (true)
    (x.nonprofit501c3Received214_15ForLowIncomeNoInterestProgram &&
      x.ownerOccupiedAt50052_5AffordableCost && x.restrictedYears ≥ 30 &&
      x.enforcementDeedForNonprofitValuelessUnlessBreach && x.recordedAndGivenToAssessor &&
      (if x.localHousingAuthorityOrEquivalentExists then x.thatAuthorityFoundRestrictionsServePublicPurpose
        else x.cityAttorneyOrCountyCounselSoFound))

def deedPresumptionLaw (x : AffordableDeed) : Outcome Bool → Prop :=
  effectLaw (True)
    fun v => v ↔ x.recordedAndGivenToAssessor ∧ x.enforcementDeedForNonprofitValuelessUnlessBreach ∧
      (x.localHousingAuthorityOrEquivalentExists → x.thatAuthorityFoundRestrictionsServePublicPurpose) ∧
      (¬x.localHousingAuthorityOrEquivalentExists → x.cityAttorneyOrCountyCounselSoFound) ∧
      29 < x.restrictedYears ∧ x.ownerOccupiedAt50052_5AffordableCost ∧
      x.nonprofit501c3Received214_15ForLowIncomeNoInterestProgram

theorem deedPresumption_agrees (x : AffordableDeed) (y : Outcome Bool) :
    deedPresumptionRun x = y ↔ deedPresumptionLaw x y := by
  apply effect_agrees
  · simp
  · intro v; rw [bool_equivalence]; simp; grind

def deedPresumption : Rule := rule deedPresumptionLaw deedPresumptionRun deedPresumption_agrees ⟨true,true,30,true,true,false,true,true⟩


structure BuildingInstallment where
  due : Date
  currentDate : Date
  claimDate : Date
  evidenceThisYearOf214gApplicationIncluding254 : Bool
  evidenceThisYearWithCtcacReservationOrHcdAwardCopy : Bool
  construction214_2 : Bool
  portionOfIneligibleImprovementOrUnrestrictedUnit : Bool
  assessorFoundIneligibleAfterReview : Bool
  developedFor214g : Bool
  deriving Repr, ToJson, FromJson


def suspendCollectionRun (x : BuildingInstallment) : Outcome Bool :=
  ordinaryWhen (x.due.valid && x.currentDate.valid && x.claimDate.valid &&
    x.currentDate.stamp ≥ x.due.stamp && x.claimDate.stamp ≤ x.currentDate.stamp &&
    x.due.stamp ≥ 20251210 && x.due.stamp ≤ 20310410)
    (x.evidenceThisYearOf214gApplicationIncluding254 &&
      x.evidenceThisYearWithCtcacReservationOrHcdAwardCopy && x.construction214_2 &&
      !x.portionOfIneligibleImprovementOrUnrestrictedUnit && !x.assessorFoundIneligibleAfterReview &&
      (x.developedFor214g || x.currentDate.stamp ≤ (months x.claimDate 48).stamp))

def suspendCollectionLaw (x : BuildingInstallment) : Outcome Bool → Prop :=
  effectLaw (x.claimDate.stamp ≤ x.currentDate.stamp ∧ x.due.stamp ≤ x.currentDate.stamp ∧
    20251210 ≤ x.due.stamp ∧ x.due.stamp ≤ 20310410 ∧
    x.claimDate.valid ∧ x.currentDate.valid ∧ x.due.valid)
    fun v => v ↔ ((months x.claimDate 48).stamp < x.currentDate.stamp → x.developedFor214g) ∧
      ¬x.assessorFoundIneligibleAfterReview ∧ ¬x.portionOfIneligibleImprovementOrUnrestrictedUnit ∧
      x.construction214_2 ∧ x.evidenceThisYearWithCtcacReservationOrHcdAwardCopy ∧
      x.evidenceThisYearOf214gApplicationIncluding254

theorem suspendCollection_agrees (x : BuildingInstallment) (y : Outcome Bool) :
    suspendCollectionRun x = y ↔ suspendCollectionLaw x y := by
  apply effect_agrees
  · simp; grind
  · intro v; rw [bool_equivalence]; simp; grind

def suspendCollection : Rule := rule suspendCollectionLaw suspendCollectionRun suspendCollection_agrees ⟨⟨2025,12,10⟩,⟨2025,12,11⟩,⟨2025,5,1⟩,true,true,true,false,false,false⟩


structure ModernRefund where
  originalTaxDue : Date
  june30PriorFiscalYearNetAnnualRateBasisPoints : Int
  missed30DaysAfterMailed2635Notice : Bool
  refundCents : Nat
  periodYearsNumerator : Nat
  periodYearsDenominator : Nat
  otherClaimUnder69_69_3Or170RefundedWithin120DaysOfAuthorization : Bool
  deriving Repr, ToJson, FromJson


def refundRateRun (x : ModernRefund) : Outcome Int :=
  ordinaryWhen (x.originalTaxDue.valid && x.originalTaxDue.stamp ≥ 19930301 && x.periodYearsDenominator > 0)
    (let bp := max 300 x.june30PriorFiscalYearNetAnnualRateBasisPoints
      let timeWeighted := (x.refundCents * x.periodYearsNumerator : Nat)
      if x.missed30DaysAfterMailed2635Notice || x.otherClaimUnder69_69_3Or170RefundedWithin120DaysOfAuthorization ||
          timeWeighted * bp.toNat < 10000000 * x.periodYearsDenominator then 0 else bp)

def refundRateLaw (x : ModernRefund) : Outcome Int → Prop :=
  effectLaw (0 < x.periodYearsDenominator ∧ 19930301 ≤ x.originalTaxDue.stamp ∧ x.originalTaxDue.valid)
    fun v => let pay := ¬x.missed30DaysAfterMailed2635Notice ∧
        1000 * (10000 * x.periodYearsDenominator) ≤
          x.refundCents * x.periodYearsNumerator * (max 300 x.june30PriorFiscalYearNetAnnualRateBasisPoints).toNat ∧
        ¬x.otherClaimUnder69_69_3Or170RefundedWithin120DaysOfAuthorization
      (¬pay ∧ v = 0) ∨ (pay ∧ 300 ≤ v ∧ x.june30PriorFiscalYearNetAnnualRateBasisPoints ≤ v ∧
        (v = 300 ∨ v = x.june30PriorFiscalYearNetAnnualRateBasisPoints))

theorem refundRate_agrees (x : ModernRefund) (y : Outcome Int) :
    refundRateRun x = y ↔ refundRateLaw x y := by
  apply effect_agrees
  · simp; grind
  · intro v; dsimp; simp; grind

def refundRate : Rule := rule refundRateLaw refundRateRun refundRate_agrees ⟨⟨2025,4,10⟩,500,false,40000,1,2,false⟩

end TaxLaw.CheckCalifornia.Recent
