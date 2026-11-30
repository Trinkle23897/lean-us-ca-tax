import TaxLaw.SingleRuleBinding
import TaxLaw.AuthorizedWager
import TaxLaw.CollectionPeriod
import TaxLaw.ExciseFuel
import TaxLaw.FuelReturns
import TaxLaw.RetailReceipts
import TaxLaw.TaxableGoods
import TaxLaw.TwoPetitions

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive RecordedExcisesFrom60360Question where
  | unlicensedDieselCA60360 («listedUnlicensed» : Bool) («taxPenaltyInterest» : Nat)
  | actionCA60363 («requiredRequest» : Bool)
  | monthlySupplierCA7651 («period» : Date) («authorized» : Option Date) («amount» : Nat) («priorForPeriod» : Nat)
  | floorReturnCA7653_1 («taxApplies» : Bool) («amount» : Nat)
  | floorReturnCA7653_2 («taxApplies» : Bool) («amount» : Nat)
  | actionCA7729 («requiredRequest» : Bool)
  | vendorCreditCA8751_5 («permitValid» : Bool) («dueSameFuel» : Nat) («payment» : Nat)
  | accompanyCA8753 («taxDue» : Nat)
  | alternativesCA8755 («authorized» : Bool) («periodMonths» : Nat)
  | booksUS4102 («recordsRequired» : Bool)
  | leviableCategoryUS4181 («taxableManufacturerSale» : Bool) («statutoryTenPercentClass» : Bool) («priceDollars» : Nat)
  | handicraftUS4225 («nativeHandicraftQualifyingMakerAndLocation» : Bool)
  | continuingProhibitionsUS4422 («taxPaid» : Bool)
  | additionalChecksUS4423 («inspectionNeedful» : Bool)
  | partnershipUS4902 («partnersOperatingAtOnePlace» : Nat)
  | secondLocationUS4903 («differentPlace» : Bool) («special4411» : Bool) («storageOrOtherException» : Bool)
  | statePenaltyUS4906 («specialTaxPaid» : Bool)
  | federalServiceUS4907 («federalAgency» : Bool) («section4411» : Bool) («statutoryExemption» : Bool)
  | cumulativeCA34021 («otherwise» : Nat) («exciseDue» : Nat)
  deriving Repr, ToJson, FromJson

def recordedExcisesFrom60360Plan : RecordedExcisesFrom60360Question → Plan Finding
  | .unlicensedDieselCA60360 a0 a1 =>
    let d : SourceReading.Decision Nat := ExciseAssessment.unlicensedDiesel_60360.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"60360",[alternative d (a0) (a1) (0) rfl]⟩
  | .actionCA60363 a0 =>
    let d : SourceReading.Decision String := ExciseAssessment.action_60363.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"60363",[[computed d]]⟩
  | .monthlySupplierCA7651 a0 a1 a2 a3 =>
    let d : SourceReading.Decision (Date × Nat) := ExciseAssessment.monthlySupplier_7651.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"7651",[[computed d]]⟩
  | .floorReturnCA7653_1 a0 a1 =>
    let d : SourceReading.Decision (Option (Date × Nat)) := ExciseAssessment.floorReturn_7653_1.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"7653.1",[[optional d]]⟩
  | .floorReturnCA7653_2 a0 a1 =>
    let d : SourceReading.Decision (Option (Date × Nat)) := ExciseAssessment.floorReturn_7653_2.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"7653.2",[[optional d]]⟩
  | .actionCA7729 a0 =>
    let d : SourceReading.Decision String := ExciseAssessment.action_7729.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"7729",[[computed d]]⟩
  | .vendorCreditCA8751_5 a0 a1 a2 =>
    let d : SourceReading.Decision Nat := ExciseAssessment.vendorCredit_8751_5.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"8751.5",[[computed d]]⟩
  | .accompanyCA8753 a0 =>
    let d : SourceReading.Decision (Nat × String) := ExciseAssessment.accompany_8753.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"8753",[[computed d]]⟩
  | .alternativesCA8755 a0 a1 =>
    let d : SourceReading.Decision Bool := ExciseAssessment.alternatives_8755.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"8755",[[predicate d]]⟩
  | .booksUS4102 a0 =>
    let d : SourceReading.Decision String := SpecialExcise.books.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"US:4102",[[computed d]]⟩
  | .leviableCategoryUS4181 a0 a1 a2 =>
    let d : SourceReading.Decision Nat := SpecialExcise.leviableCategory.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"US:4181",[[computed d]]⟩
  | .handicraftUS4225 a0 =>
    let d : SourceReading.Decision String := SpecialExcise.handicraft.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"US:4225",[[computed d]]⟩
  | .continuingProhibitionsUS4422 a0 =>
    let d : SourceReading.Decision String := SpecialExcise.continuingProhibitions.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"US:4422",[[computed d]]⟩
  | .additionalChecksUS4423 a0 =>
    let d : SourceReading.Decision String := SpecialExcise.additionalChecks.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"US:4423",[[computed d]]⟩
  | .partnershipUS4902 a0 =>
    let d : SourceReading.Decision String := SpecialExcise.partnership.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"US:4902",[[computed d]]⟩
  | .secondLocationUS4903 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := SpecialExcise.secondLocation.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"US:4903",[[qualified d (a0 && !a1) a2 rfl]]⟩
  | .statePenaltyUS4906 a0 =>
    let d : SourceReading.Decision String := SpecialExcise.statePenalty.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"US:4906",[[computed d]]⟩
  | .federalServiceUS4907 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := SpecialExcise.federalService.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"US:4907",[[qualified d (a0 && !a1) a2 rfl]]⟩
  | .cumulativeCA34021 a0 a1 =>
    let d : SourceReading.Decision Nat := RetailExcise.cumulative_34021.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"34021",[[computed d]]⟩

def recordedExcisesFrom60360Rule := readPlan recordedExcisesFrom60360Plan
theorem recordedExcisesFrom60360_cases (k : String) (x : RecordedExcisesFrom60360Question) (v : Judgments Finding) :
    resolve (recordedExcisesFrom60360Rule k) x = some v ↔ permits (recordedExcisesFrom60360Rule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
