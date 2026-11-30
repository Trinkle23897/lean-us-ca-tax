import TaxLaw.SingleRuleBinding
import TaxLaw.CountyDisclosures
import TaxLaw.LocalRoll
import TaxLaw.MarketEvidence
import TaxLaw.PhysicalMaterials
import TaxLaw.PipeROW
import TaxLaw.PlaneTax
import TaxLaw.ShipsInPort

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive RecordedValuationQuestion where
  | carrierCA1016 («transportsGoods» : Bool) («byWater» : Bool) («withinState» : Bool)
  | contentCA1021 («description» : Bool) («value» : Bool) («consignor» : Bool) («consignee» : Bool)
  | transitPenaltyCA1022 («articleViolated» : Bool)
  | crossingCA1136 («lawful» : Bool) («regularPassengersAndFreightByWater» : Bool) («fixedTermini» : Nat)
  | outsideDocumentationCA1138 («nonState» : Bool) («partlyInState» : Bool) («resident» : Bool)
  | faaCA1150 («coveredAirCarrier» : Bool) («statutoryAirTransportation» : Bool) («effectiveFAA» : Bool)
  | federalLimitCA1156 («otherwiseTaxable» : Bool) («federalAllows» : Bool)
  | missingHeirCA982_1 («stateDistributionUnlocated» : Bool) («specialLiability» : Bool)
  | litigatedCA983 («inLitigation» : Bool) («statutoryCustodian» : Bool) («office» : String)
  | tollRoadCA984 («qualifyingDitchOrRoad» : Bool) («dollarsPerMile» : Nat) («inCountyHundredths» : Nat)
  | artistCA986 («artistOwns» : Bool) («everSold» : Bool) («exhibitedForProfit» : Bool) («materialValue» : Nat)
  | localOutsideCA987 («outsideLocalOwner» : Bool) («ratios1966And1967» : Bool) («computedByLien» : Bool)
  | noPawnbrokerCA989 («unredeemedInPossession» : Bool) («ownsToDispose» : Bool)
  | migratoryCA990 («multicounty» : Bool) («elect» : Bool) («withTimeProration» : Bool)
  | preserveSettlementCA401_12 («separate» : Bool) («prior» : Bool) («countyAndTaxpayer» : Bool)
  | boardDataCA401_5 («costData» : Bool) («commercialIndustrial» : Bool) («heardReviewedApproved» : Bool) («suppliedOtherNecessary» : Bool) («locallyAdapted» : Bool)
  | cultivationCA402 («sameQuality» : Bool) («situatedAlike» : Bool) («a» : Nat) («b» : Nat)
  | mustRecordCA402_2 («agency» : Bool) («affordableOwnerOccupied» : Bool)
  | healthLimitsCA402_3 («statutoryCovenant» : Bool) («code» : String)
  | landPatentCA403 («boughtState» : Bool) («patented» : Bool) («value» : Nat) («principalDue» : Nat)
  | locationCA404 («taxable» : Bool) («stateAssessed» : Bool) («taxingAgencyAtSite» : Nat)
  | periodicCA405_5 («underXIIIA» : Bool) («restrictedByLaw» : Bool)
  | statisticsCA407 («julyFirstMonday» : Nat)
  | coverageCA601 («due» : List Nat) («onRoll» : List Nat)
  | splitCA607 («landAssessed» : Nat) («improvementsAssessed» : Nat)
  | entryCA607_5 («separateMineOrMineral» : Bool) («wording» : String)
  | sameAssesseeCA608 («same» : Bool) («oppositeLand» : Bool)
  | improvementLiabilityCA609 («landExempt» : Bool) («improvementsTaxable» : Bool) («value» : Nat)
  | absentOwnerCA611 («known» : Option String) («real» : Bool) («recorder» : Option String)
  | representativeCA612 («statutoryRepresentative» : Bool) («designated» : Bool) («enteredSeparately» : Bool)
  | entryDefaultCA614 («taxDefaulted» : Bool) («declared» : Date)
  | indexToCollectorCA615 («indexPrescribedComplete» : Bool) («delivered» : Date) («extendedRollDelivery» : Date)
  | giveAuditorCA617 («completed» : Bool) («deliveredAsSoon» : Bool)
  | alternativeLayoutCA618 («machinePrepared» : Bool) («boardPrescribed» : Bool)
  | leaseCA623 («leasedPersonalLocalSameTaxpayer» : Bool) («noContraryEvidence» : Bool) («primaryCountyPlace» : Nat)
  | officialInspectionCA646 («officeHours» : Bool) («assessesForLocalAgency» : Bool)
  deriving Repr, ToJson, FromJson

def recordedValuationPlan : RecordedValuationQuestion → Plan Finding
  | .carrierCA1016 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := AssetSitus.carrier.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"1016",[[predicate d]]⟩
  | .contentCA1021 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := AssetSitus.content.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"1021",[[predicate d]]⟩
  | .transitPenaltyCA1022 a0 =>
    let d : SourceReading.Decision (Option String) := AssetSitus.transitPenalty.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"1022",[[optional d]]⟩
  | .crossingCA1136 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := AssetSitus.crossing.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"1136",[[predicate d]]⟩
  | .outsideDocumentationCA1138 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := AssetSitus.outsideDocumentation.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"1138",[[predicate d]]⟩
  | .faaCA1150 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := AssetSitus.faa.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"1150",[[predicate d]]⟩
  | .federalLimitCA1156 a0 a1 =>
    let d : SourceReading.Decision Bool := AssetSitus.federalLimit.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"1156",[[predicate d]]⟩
  | .missingHeirCA982_1 a0 a1 =>
    let d : SourceReading.Decision (Option (String × Bool)) := AssetSitus.missingHeir.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"982.1",[[optional d]]⟩
  | .litigatedCA983 a0 a1 a2 =>
    let d : SourceReading.Decision (Option (String × String)) := AssetSitus.litigated.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"983",[[optional d]]⟩
  | .tollRoadCA984 a0 a1 a2 =>
    let d : SourceReading.Decision (Option Nat) := AssetSitus.tollRoad.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"984",[[optional d]]⟩
  | .artistCA986 a0 a1 a2 a3 =>
    let d : SourceReading.Decision (Option Nat) := AssetSitus.artist.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"986",[[optional d]]⟩
  | .localOutsideCA987 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := AssetSitus.localOutside.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"987",[[implication d a0 ((a1 && a2)) rfl]]⟩
  | .noPawnbrokerCA989 a0 a1 =>
    let d : SourceReading.Decision Bool := AssetSitus.noPawnbroker.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"989",[[qualified d (a0) a1 rfl]]⟩
  | .migratoryCA990 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := AssetSitus.migratory.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"990",[[predicate d]]⟩
  | .preserveSettlementCA401_12 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := CountyMarket.preserveSettlement.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"401.12",[[predicate d]]⟩
  | .boardDataCA401_5 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision Bool := CountyMarket.boardData.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"401.5",[[predicate d]]⟩
  | .cultivationCA402 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := CountyMarket.cultivation.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"402",[[predicate d]]⟩
  | .mustRecordCA402_2 a0 a1 =>
    let d : SourceReading.Decision Bool := CountyMarket.mustRecord.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"402.2",[[predicate d]]⟩
  | .healthLimitsCA402_3 a0 a1 =>
    let d : SourceReading.Decision Bool := CountyMarket.healthLimits.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"402.3",[[predicate d]]⟩
  | .landPatentCA403 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Nat := CountyMarket.landPatent.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"403",[alternative d (a0 && !a1) (a2-a3) (a2) rfl]⟩
  | .locationCA404 a0 a1 a2 =>
    let d : SourceReading.Decision (Option Nat) := CountyMarket.location.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"404",[[optional d]]⟩
  | .periodicCA405_5 a0 a1 =>
    let d : SourceReading.Decision (Option Bool) := CountyMarket.periodic.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"405.5",[[optional d]]⟩
  | .statisticsCA407 a0 =>
    let d : SourceReading.Decision (Option Nat) := CountyMarket.statistics.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"407",[[optional d]]⟩
  | .coverageCA601 a0 a1 =>
    let d : SourceReading.Decision Bool := CountyMarket.coverage.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"601",[[predicate d]]⟩
  | .splitCA607 a0 a1 =>
    let d : SourceReading.Decision (Nat × Nat) := CountyMarket.split.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"607",[[computed d]]⟩
  | .entryCA607_5 a0 a1 =>
    let d : SourceReading.Decision Bool := CountyMarket.entry.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"607.5",[[predicate d]]⟩
  | .sameAssesseeCA608 a0 a1 =>
    let d : SourceReading.Decision Bool := CountyMarket.sameAssessee.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"608",[[implication d a0 (a1) rfl]]⟩
  | .improvementLiabilityCA609 a0 a1 a2 =>
    let d : SourceReading.Decision (Option (Nat × Nat × Bool)) := CountyMarket.improvementLiability.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"609",[[optional d]]⟩
  | .absentOwnerCA611 a0 a1 a2 =>
    let d : SourceReading.Decision String := CountyMarket.absentOwner.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"611",[[computed d]]⟩
  | .representativeCA612 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := CountyMarket.representative.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"612",[[implication d a0 ((a1 && a2)) rfl]]⟩
  | .entryDefaultCA614 a0 a1 =>
    let d : SourceReading.Decision (Option Date) := CountyMarket.entryDefault.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"614",[[optional d]]⟩
  | .indexToCollectorCA615 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := CountyMarket.indexToCollector.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"615",[[predicate d]]⟩
  | .giveAuditorCA617 a0 a1 =>
    let d : SourceReading.Decision Bool := CountyMarket.giveAuditor.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"617",[[implication d a0 (a1) rfl]]⟩
  | .alternativeLayoutCA618 a0 a1 =>
    let d : SourceReading.Decision Bool := CountyMarket.alternativeLayout.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"618",[[predicate d]]⟩
  | .leaseCA623 a0 a1 a2 =>
    let d : SourceReading.Decision (Bool × Option Nat) := CountyMarket.lease.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"623",[[computed d]]⟩
  | .officialInspectionCA646 a0 a1 =>
    let d : SourceReading.Decision Bool := CountyMarket.officialInspection.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"646",[[predicate d]]⟩

def recordedValuationRule := readPlan recordedValuationPlan
theorem recordedValuation_cases (k : String) (x : RecordedValuationQuestion) (v : Judgments Finding) :
    resolve (recordedValuationRule k) x = some v ↔ permits (recordedValuationRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
