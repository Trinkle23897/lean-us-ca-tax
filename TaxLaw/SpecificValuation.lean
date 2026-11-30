import TaxLaw.SingleArticleOutcomes
import TaxLaw.AssessorTypes
import TaxLaw.BusinessAppraisal
import TaxLaw.CountyAppealEvidence
import TaxLaw.CountyDocuments
import TaxLaw.CountyRecordsAndAuthority
import TaxLaw.IndividualRules
import TaxLaw.LandOrGoods
import TaxLaw.LeasePossession
import TaxLaw.MarketEvidence
import TaxLaw.ShipsInPort

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive SpecificValuationTest where
  | byCA_1017 («facts» : TaxLaw.AssetSitus.Freight)
  | byCA_1018 («facts» : TaxLaw.AssetSitus.Freight)
  | byCA_1019 («facts» : TaxLaw.AssetSitus.Freight)
  | byCA_1020 («facts» : TaxLaw.AssetSitus.Freight)
  | byCA_1137 («facts» : TaxLaw.AssetSitus.Transport)
  | byCA_1139 («facts» : TaxLaw.AssetSitus.Vessel)
  | byCA_1140 («facts» : TaxLaw.AssetSitus.Vessel)
  | byCA_1141 («facts» : TaxLaw.AssetSitus.Vessel)
  | byCA_402_5 («facts» : TaxLaw.CountyMarket.Sale)
  | byCA_402_95 («facts» : TaxLaw.CountyMarket.Rent)
  | byCA_402_9 («facts» : TaxLaw.CountyMarket.Rent)
  | byCA_103 («facts» : TaxLaw.Parcel.Asset)
  | byCA_107_10 («publicProjectLowAndAffordable» : Bool × Bool × Bool)
  | byCA_109 («stateOrAdequateRealLien» : Bool × Bool)
  | byCA_110_5 («ordinaryAndPrescribed» : Nat × Option Nat)
  | byCA_115 («legalEquitable» : Bool × Bool)
  | byCA_117 («facts» : TaxLaw.Date)
  | byCA_118 («dates» : TaxLaw.Date × TaxLaw.Date × TaxLaw.Date)
  | byCA_121 («stateCountyCityAssessingLevyingDistrict» : Bool × Bool × Bool)
  | byCA_124 («lienInDefaultAmount» : Bool × Bool)
  | byCA_155_3 («facts» : TaxLaw.Parcel.OfficeTime)
  | byCA_155 («facts» : TaxLaw.Parcel.OfficeTime)
  | byCA_156 («facts» : TaxLaw.Parcel.ShortName)
  | byCA_160 («countyActionSitus» : Bool × String)
  | byCA_162_5 («noncountyLawCountyFeeNonstate» : Bool × Bool × Bool)
  deriving Repr, ToJson, FromJson

inductive SpecificValuationResult where
  | test (value : SourceReading.Decision (Bool))
  | amountOrCount (value : SourceReading.Decision (Nat))
  | resultCA_1019 (value : SourceReading.Decision (Option Nat))
  | instruction (value : SourceReading.Decision (String))
  | resultCA_1137 (value : SourceReading.Decision (TaxLaw.AssetSitus.Counties))
  | resultCA_1139 (value : SourceReading.Decision (List Nat))
  | resultCA_117 (value : SourceReading.Decision (TaxLaw.Date))
  | resultCA_155_3 (value : SourceReading.Decision (Nat × String))
  | resultCA_160 (value : SourceReading.Decision (String × String))
  | resultCA_162_5 (value : SourceReading.Decision (String × Bool))
  deriving Repr, ToJson, DecidableEq

def specificValuationPlan : SpecificValuationTest → Plan SpecificValuationResult
  | .byCA_1017 x =>
    ⟨"1017",[singleArticle AssetSitus.cargo.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_1018 x =>
    ⟨"1018",[singleArticle AssetSitus.owner.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_1019 x =>
    ⟨"1019",[singleArticle AssetSitus.freightSite.rule .resultCA_1019
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_1020 x =>
    ⟨"1020",[singleArticle AssetSitus.manifest.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_1137 x =>
    ⟨"1137",[singleArticle AssetSitus.ferryboat.rule .resultCA_1137
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_1139 x =>
    ⟨"1139",[singleArticle AssetSitus.mooringNotice.rule .resultCA_1139
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_1140 x =>
    ⟨"1140",[singleArticle AssetSitus.documentPort.rule .resultCA_1139
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_1141 x =>
    ⟨"1141",[singleArticle AssetSitus.notDocumented.rule .resultCA_1139
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_402_5 x =>
    ⟨"402.5",[singleArticle CountyMarket.nearby.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_402_95 x =>
    ⟨"402.95",[singleArticle CountyMarket.housingCredit.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_402_9 x =>
    ⟨"402.9",[singleArticle CountyMarket.lender.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_103 x =>
    ⟨"103",[singleArticle Parcel.property.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_107_10 x =>
    ⟨"107.10",[singleArticle Parcel.publicHousing.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_109 x =>
    ⟨"109",[singleArticle Parcel.separation.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_110_5 x =>
    ⟨"110.5",[singleArticle Parcel.lawfulStandard.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_115 x =>
    ⟨"115",[singleArticle Parcel.anyInterest.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_117 x =>
    ⟨"117",[singleArticle Parcel.taxLien.rule .resultCA_117
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_118 x =>
    ⟨"118",[singleArticle Parcel.yearLimits.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_121 x =>
    ⟨"121",[singleArticle Parcel.taxAgency.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_124 x =>
    ⟨"124",[singleArticle Parcel.presentTax.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_155_3 x =>
    ⟨"155.3",[singleArticle Parcel.extendController.rule .resultCA_155_3
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_155 x =>
    ⟨"155",[singleArticle Parcel.extendBoard.rule .resultCA_155_3
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_156 x =>
    ⟨"156",[singleArticle Parcel.abbreviation.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_160 x =>
    ⟨"160",[singleArticle Parcel.situsService.rule .resultCA_160
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_162_5 x =>
    ⟨"162.5",[singleArticle Parcel.recorderProcess.rule .resultCA_162_5
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def specificValuationRule := readPlan specificValuationPlan
theorem specificValuation_cases (k : String) (x : SpecificValuationTest) (v : Judgments SpecificValuationResult) :
    resolve (specificValuationRule k) x = some v ↔ permits (specificValuationRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
