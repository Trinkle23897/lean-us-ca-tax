import TaxLaw.SingleRuleBinding
import TaxLaw.AppraisalWindow
import TaxLaw.AssessorTypes
import TaxLaw.BusinessAppraisal
import TaxLaw.CountyDocuments
import TaxLaw.HorseScope
import TaxLaw.HorseTax
import TaxLaw.MobileHomes
import TaxLaw.PropertyAdvice

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive RecordedValuationFrom5712Question where
  | noFoalCA5712 («mare» : Bool) («days» : Nat)
  | stakesWinnerCA5713 («broodWon» : Bool) («ownersPaid» : Bool) («recognizedInvitation» : Bool)
  | stakesProducerCA5714 («offspringWon» : Bool) («ownersPaid» : Bool) («recognizedInvitation» : Bool)
  | stakesYoungCA5715 («age» : Nat) («winner» : Bool) («producer» : Bool)
  | youngYearCA5716 («born» : Nat) («year» : Nat)
  | currentFoalCA5716_5 («born» : Nat) («year» : Nat)
  | threeDaysCA5719 («days» : Nat)
  | immediateCA5764 («jeopardized» : Bool) («assessed» : Nat)
  | periodCA5766 («due» : Date) («assessment» : Date)
  | filingPenaltyCA5767 («late» : Bool) («fraudulent» : Bool) («taxDollars» : Nat) («lateCents» : Nat)
  | businessBooksCA5768 («requested» : Bool) («caPrincipal» : Bool) («agreed» : Bool)
  | transferTaxCA5783 («otherCounty» : Bool) («amountDueOther» : Nat)
  | homeBasisCA5804 («adjustedRetained» : Nat) («newConstruction» : Nat)
  | generalRulesCA5810 («otherwiseProvided» : Bool)
  | resaleCA5815 («removed» : Bool) («dealerBusiness» : Bool) («resale» : Bool) («held» : Bool) («personal» : Bool)
  | newTitlesCA5841 («registration» : Date)
  | exchangeCA5842 («relevant» : Bool) («agencyPair» : Bool)
  | appraiserCA5907 («solelyDollars» : Bool) («methodology» : Bool)
  | historicReportCA5910 («date» : Date)
  | contextCA101 («displacedByContext» : Bool)
  | machineCA109_5 («mechanicallyPreparedByAssessor» : Bool)
  | platCA116 («plat» : Bool)
  | sittingCA119 («supervisorsAsEqualizers» : Bool)
  | revenueDistrictCA122 («cityOrDistrictWithCountyAssessmentAndCollection» : Bool)
  | currentRollCA125 («propertyWithCurrentTaxLien» : Bool)
  | rollEntriesCA136 («taxAssessmentEntered» : Bool)
  | regulationSalesCA158 («taxSaleDeedOrRedemptionProcedure» : Bool)
  | toAgencyCA175 («d» : Date) («e» : Date) («on» : Option Date) («invalid» : Bool)
  | reportChangeCA90 («reportable» : Bool)
  deriving Repr, ToJson, FromJson

def recordedValuationFrom5712Plan : RecordedValuationFrom5712Question → Plan Finding
  | .noFoalCA5712 a0 a1 =>
    let d : SourceReading.Decision Bool := SpecialAssets.noFoal.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"5712",[[predicate d]]⟩
  | .stakesWinnerCA5713 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := SpecialAssets.stakesWinner.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"5713",[[predicate d]]⟩
  | .stakesProducerCA5714 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := SpecialAssets.stakesProducer.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"5714",[[predicate d]]⟩
  | .stakesYoungCA5715 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := SpecialAssets.stakesYoung.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"5715",[[predicate d]]⟩
  | .youngYearCA5716 a0 a1 =>
    let d : SourceReading.Decision Bool := SpecialAssets.youngYear.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"5716",[[predicate d]]⟩
  | .currentFoalCA5716_5 a0 a1 =>
    let d : SourceReading.Decision Bool := SpecialAssets.currentFoal.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"5716.5",[[predicate d]]⟩
  | .threeDaysCA5719 a0 =>
    let d : SourceReading.Decision Bool := SpecialAssets.threeDays.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"5719",[[predicate d]]⟩
  | .immediateCA5764 a0 a1 =>
    let d : SourceReading.Decision (Option Nat) := SpecialAssets.immediate.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"5764",[[optional d]]⟩
  | .periodCA5766 a0 a1 =>
    let d : SourceReading.Decision Bool := SpecialAssets.period.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"5766",[[predicate d]]⟩
  | .filingPenaltyCA5767 a0 a1 a2 a3 =>
    let d : SourceReading.Decision (Option Nat) := SpecialAssets.filingPenalty.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"5767",[[optional d]]⟩
  | .businessBooksCA5768 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := SpecialAssets.businessBooks.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"5768",[[predicate d]]⟩
  | .transferTaxCA5783 a0 a1 =>
    let d : SourceReading.Decision (Option (Nat × Bool)) := SpecialAssets.transferTax.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"5783",[[optional d]]⟩
  | .homeBasisCA5804 a0 a1 =>
    let d : SourceReading.Decision Nat := SpecialAssets.homeBasis.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"5804",[[computed d]]⟩
  | .generalRulesCA5810 a0 =>
    let d : SourceReading.Decision Bool := SpecialAssets.generalRules.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"5810",[[predicate d]]⟩
  | .resaleCA5815 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision Bool := SpecialAssets.resale.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"5815",[[predicate d]]⟩
  | .newTitlesCA5841 a0 =>
    let d : SourceReading.Decision Date := SpecialAssets.newTitles.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"5841",[[computed d]]⟩
  | .exchangeCA5842 a0 a1 =>
    let d : SourceReading.Decision Bool := SpecialAssets.exchange.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"5842",[[predicate d]]⟩
  | .appraiserCA5907 a0 a1 =>
    let d : SourceReading.Decision (Bool × Bool) := SpecialAssets.appraiser.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"5907",[[computed d]]⟩
  | .historicReportCA5910 a0 =>
    let d : SourceReading.Decision Bool := SpecialAssets.historicReport.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"5910",[[predicate d]]⟩
  | .contextCA101 a0 =>
    let d : SourceReading.Decision Bool := Parcel.context.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"101",[[predicate d]]⟩
  | .machineCA109_5 a0 =>
    let d : SourceReading.Decision String := Parcel.machine.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"109.5",[[computed d]]⟩
  | .platCA116 a0 =>
    let d : SourceReading.Decision String := Parcel.plat.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"116",[[computed d]]⟩
  | .sittingCA119 a0 =>
    let d : SourceReading.Decision String := Parcel.sitting.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"119",[[computed d]]⟩
  | .revenueDistrictCA122 a0 =>
    let d : SourceReading.Decision String := Parcel.revenueDistrict.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"122",[[computed d]]⟩
  | .currentRollCA125 a0 =>
    let d : SourceReading.Decision String := Parcel.currentRoll.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"125",[[computed d]]⟩
  | .rollEntriesCA136 a0 =>
    let d : SourceReading.Decision String := Parcel.rollEntries.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"136",[[computed d]]⟩
  | .regulationSalesCA158 a0 =>
    let d : SourceReading.Decision String := Parcel.regulationSales.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"158",[[computed d]]⟩
  | .toAgencyCA175 a0 a1 a2 a3 =>
    let d : SourceReading.Decision (Date × Bool) := Parcel.toAgency.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"175",[[computed d]]⟩
  | .reportChangeCA90 a0 =>
    let d : SourceReading.Decision String := Parcel.reportChange.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"90",[[computed d]]⟩

def recordedValuationFrom5712Rule := readPlan recordedValuationFrom5712Plan
theorem recordedValuationFrom5712_cases (k : String) (x : RecordedValuationFrom5712Question) (v : Judgments Finding) :
    resolve (recordedValuationFrom5712Rule k) x = some v ↔ permits (recordedValuationFrom5712Rule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
