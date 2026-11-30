import TaxLaw.SingleArticleOutcomes
import TaxLaw.ElectricUse
import TaxLaw.IndividualRules
import TaxLaw.RailDates

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive SpecificTransportTest where
  | byCA_11337 («facts» : TaxLaw.Railcars.Calendar)
  | byCA_11651_5 («facts» : TaxLaw.Railcars.Calendar)
  | byCA_40045 («facts» : TaxLaw.Utilities.Electric)
  | byCA_40046 («facts» : TaxLaw.Utilities.Electric)
  deriving Repr, ToJson, FromJson

inductive SpecificTransportResult where
  | resultCA_11337 (value : SourceReading.Decision (TaxLaw.Date × TaxLaw.Date))
  | resultCA_11651_5 (value : SourceReading.Decision (TaxLaw.Railcars.Schedule))
  | resultCA_40045 (value : SourceReading.Decision (Option Bool))
  | amountOrCount (value : SourceReading.Decision (Nat))
  deriving Repr, ToJson, DecidableEq

def specificTransportPlan : SpecificTransportTest → Plan SpecificTransportResult
  | .byCA_11337 x =>
    ⟨"11337",[singleArticle Railcars.inspection_11337.rule .resultCA_11337
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_11651_5 x =>
    ⟨"11651.5",[singleArticle Railcars.delay_11651_5.rule .resultCA_11651_5
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_40045 x =>
    ⟨"40045",[singleArticle Utilities.situs_40045.rule .resultCA_40045
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_40046 x =>
    ⟨"40046",[singleArticle Utilities.meter_40046.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def specificTransportRule := readPlan specificTransportPlan
theorem specificTransport_cases (k : String) (x : SpecificTransportTest) (v : Judgments SpecificTransportResult) :
    resolve (specificTransportRule k) x = some v ↔ permits (specificTransportRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
