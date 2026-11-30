import TaxLaw.SingleArticleOutcomes
import TaxLaw.AircraftRoll
import TaxLaw.AnnualHomeTax
import TaxLaw.AppraisalWindow
import TaxLaw.BusinessAppraisal
import TaxLaw.CountyDocuments
import TaxLaw.HorseScope
import TaxLaw.IndividualRules
import TaxLaw.OpenValuation
import TaxLaw.ReliefDeferral
import TaxLaw.ReplacementHome

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive SpecificValuationFromCA_168_5Test where
  | byCA_168_5 («clerkRequiredFreeAnd1181» : Bool × Bool)
  | byCA_172 («facts» : TaxLaw.Parcel.Destroyed)
  | byCA_194_2 («lastInstallmentAndDeferred» : TaxLaw.Date × Nat)
  | byCA_194_3 («afterInstallmentAndClaimsUnderOrdinance» : TaxLaw.Date × Nat)
  | byCA_194_4 («certifiedAmount» : TaxLaw.Date × Nat)
  | byCA_194_5 («receivedAmount» : TaxLaw.Date × Nat)
  | byCA_195_1 («eligibleOrdinanceSecondGovernor» : Bool × TaxLaw.Date × Bool)
  | byCA_223 («personalGrowerListedHeldAndPlantedNursery» : Bool × Bool × Bool)
  | byCA_401_3 («facts» : TaxLaw.Date)
  | byCA_401 («generalValue» : Bool × Nat)
  | byCA_81 («facts» : TaxLaw.Parcel.Filed)
  | byCA_82 («facts» : TaxLaw.Parcel.Filed)
  | byCA_423_4 («facts» : TaxLaw.RestrictedLand.Land)
  | byCA_5331 («facts» : TaxLaw.SpecialAssets.Ownership)
  | byCA_5332 («facts» : TaxLaw.SpecialAssets.Ownership)
  | byCA_5362 («facts» : TaxLaw.SpecialAssets.Aircraft)
  | byCA_5703 («facts» : TaxLaw.SpecialAssets.History)
  | byCA_5705 («facts» : TaxLaw.SpecialAssets.History)
  | byCA_5717 («facts» : TaxLaw.SpecialAssets.History)
  | byCA_5718 («facts» : TaxLaw.SpecialAssets.History)
  | byCA_5741 («facts» : TaxLaw.SpecialAssets.History)
  deriving Repr, ToJson, FromJson

inductive SpecificValuationFromCA_168_5Result where
  | instruction (value : SourceReading.Decision (String))
  | test (value : SourceReading.Decision (Bool))
  | resultCA_194_2 (value : SourceReading.Decision (TaxLaw.Date × Nat))
  | resultCA_194_4 (value : SourceReading.Decision (California.Date × Nat × String × Nat))
  | resultCA_195_1 (value : SourceReading.Decision (TaxLaw.Date × Bool × String))
  | resultCA_401_3 (value : SourceReading.Decision (TaxLaw.Date))
  | amountOrCount (value : SourceReading.Decision (Nat))
  | resultCA_423_4 (value : SourceReading.Decision (TaxLaw.RestrictedLand.Value))
  | resultCA_5362 (value : SourceReading.Decision (Option (String × Nat)))
  deriving Repr, ToJson, DecidableEq

def specificValuationFromCA_168_5Plan : SpecificValuationFromCA_168_5Test → Plan SpecificValuationFromCA_168_5Result
  | .byCA_168_5 x =>
    ⟨"168.5",[singleArticle Parcel.otherOfficer.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_172 x =>
    ⟨"172",[singleArticle Parcel.destroyedMobile.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_194_2 x =>
    ⟨"194.2",[singleArticle Parcel.reportRegular.rule .resultCA_194_2
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_194_3 x =>
    ⟨"194.3",[singleArticle Parcel.reportSupplement.rule .resultCA_194_2
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_194_4 x =>
    ⟨"194.4",[singleArticle Parcel.advanceCash.rule .resultCA_194_4
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_194_5 x =>
    ⟨"194.5",[singleArticle Parcel.recoup.rule .resultCA_194_2
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_195_1 x =>
    ⟨"195.1",[singleArticle Parcel.bothPostponed.rule .resultCA_195_1
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_223 x =>
    ⟨"223",[singleArticle Parcel.trees.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_401_3 x =>
    ⟨"401.3",[singleArticle Parcel.onLienDate.rule .resultCA_401_3
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_401 x =>
    ⟨"401",[singleArticle Parcel.fullValue.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_81 x =>
    ⟨"81",[singleArticle Parcel.valueHearing.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_82 x =>
    ⟨"82",[singleArticle Parcel.underConstruction.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_423_4 x =>
    ⟨"423.4",[singleArticle RestrictedLand.security.rule .resultCA_423_4
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_5331 x =>
    ⟨"5331",[singleArticle SpecialAssets.usForeign.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_5332 x =>
    ⟨"5332",[singleArticle SpecialAssets.publicState.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_5362 x =>
    ⟨"5362",[singleArticle SpecialAssets.atSitus.rule .resultCA_5362
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_5703 x =>
    ⟨"5703",[singleArticle SpecialAssets.entry.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_5705 x =>
    ⟨"5705",[singleArticle SpecialAssets.ownerYear.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_5717 x =>
    ⟨"5717",[singleArticle SpecialAssets.active.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_5718 x =>
    ⟨"5718",[singleArticle SpecialAssets.inactive.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_5741 x =>
    ⟨"5741",[singleArticle SpecialAssets.thisYear.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def specificValuationFromCA_168_5Rule := readPlan specificValuationFromCA_168_5Plan
theorem specificValuationFromCA_168_5_cases (k : String) (x : SpecificValuationFromCA_168_5Test) (v : Judgments SpecificValuationFromCA_168_5Result) :
    resolve (specificValuationFromCA_168_5Rule k) x = some v ↔ permits (specificValuationFromCA_168_5Rule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
