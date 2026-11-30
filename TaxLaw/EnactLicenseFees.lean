import TaxLaw.StatuteResult
import TaxLaw.LicenseValue
import TaxLaw.MotorAllocations

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactLicenseFeesInput where
  | readCA_10701 («inScope» : Bool)
  | readCA_10702 («registrationUnderVC» : Bool)
  | readCA_10703 («inScope» : Bool)
  | readCA_10704 («withinVC5004» : Bool)
  | readCA_10766 («underVehicleCode» : Bool)
  | readCA_11002 («chapterPurpose» : Bool)
  deriving Repr, ToJson, FromJson

inductive EnactLicenseFeesValue where
  | instruction (value : SourceReading.Decision (String))
  | test (value : SourceReading.Decision (Bool))
  deriving Repr, ToJson, DecidableEq

def enactLicenseFeesPlan : EnactLicenseFeesInput → Plan EnactLicenseFeesValue
  | .readCA_10701 x =>
    ⟨"10701",[SingleDecisionsLaw.singleArticle LicenseFees.title_10701.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_10702 x =>
    ⟨"10702",[SingleDecisionsLaw.singleArticle LicenseFees.vehicleClass_10702.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_10703 x =>
    ⟨"10703",[SingleDecisionsLaw.singleArticle LicenseFees.department_10703.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_10704 x =>
    ⟨"10704",[SingleDecisionsLaw.singleArticle LicenseFees.historical_10704.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_10766 x =>
    ⟨"10766",[SingleDecisionsLaw.singleArticle LicenseFees.coach_10766.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_11002 x =>
    ⟨"11002",[SingleDecisionsLaw.singleArticle LicenseFees.statutoryAppropriation_11002.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactLicenseFeesRule := readPlan enactLicenseFeesPlan
theorem enactLicenseFees_cases (k : String) (x : EnactLicenseFeesInput) (v : Judgments EnactLicenseFeesValue) :
    resolve (enactLicenseFeesRule k) x = some v ↔ permits (enactLicenseFeesRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
