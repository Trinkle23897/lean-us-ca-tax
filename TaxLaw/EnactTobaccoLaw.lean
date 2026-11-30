import TaxLaw.StatuteResult
import TaxLaw.IndustryFees

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactTobaccoLawInput where
  | readUS_5721 («unusedField1» : TaxLaw.TobaccoLaw.Role) («starting» : Bool) («ending» : Bool) («prescribedOccasion» : Bool)
  | readUS_5722 («role» : TaxLaw.TobaccoLaw.Role) («prescribedTime» : Bool)
  | readUS_5741 («unusedField1» : TaxLaw.TobaccoLaw.Role) («businessHours» : Bool) («internalRevenueOfficer» : Bool)
  deriving Repr, ToJson, FromJson

inductive EnactTobaccoLawValue where
  | test (value : SourceReading.Decision (Bool))
  | instruction (value : SourceReading.Decision (String))
  | outUS_5741 (value : SourceReading.Decision (String × Bool))
  deriving Repr, ToJson, DecidableEq

def enactTobaccoLawPlan : EnactTobaccoLawInput → Plan EnactTobaccoLawValue
  | .readUS_5721 x1 x2 x3 x4 =>
    ⟨"US:5721",[SingleDecisionsLaw.singleArticle TobaccoLaw.inventoryUpcoming.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3,x4))]⟩
  | .readUS_5722 x1 x2 =>
    ⟨"US:5722",[SingleDecisionsLaw.singleArticle TobaccoLaw.reportStatus.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readUS_5741 x1 x2 x3 =>
    ⟨"US:5741",[SingleDecisionsLaw.singleArticle TobaccoLaw.businessRecords.rule .outUS_5741
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3))]⟩

def enactTobaccoLawRule := readPlan enactTobaccoLawPlan
theorem enactTobaccoLaw_cases (k : String) (x : EnactTobaccoLawInput) (v : Judgments EnactTobaccoLawValue) :
    resolve (enactTobaccoLawRule k) x = some v ↔ permits (enactTobaccoLawRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
