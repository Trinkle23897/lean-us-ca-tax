import TaxLaw.StatuteResult
import TaxLaw.FiscalStamps
import TaxLaw.IndividualRules
import TaxLaw.InsolvencyFiling

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactDisputesInput where
  | readUS_6806 («specialTaxByBusinessOrEmployment» : Bool) («ch35Bor36BorSubtitleE» : Bool)
  | readUS_6807 («saleUnderProcess» : Bool) («requiredMarkAbsent» : Bool) («exception5688» : Bool)
  | readUS_6872 («input» : Bool × TaxLaw.Date × Option TaxLaw.Date)
  | readUS_7102 («input» : List Bool)
  deriving Repr, ToJson, FromJson

inductive EnactDisputesValue where
  | instruction (value : SourceReading.Decision (String))
  | outUS_6872 (value : SourceReading.Decision (TaxLaw.Date × TaxLaw.Date))
  | test (value : SourceReading.Decision (Bool))
  deriving Repr, ToJson, DecidableEq

def enactDisputesPlan : EnactDisputesInput → Plan EnactDisputesValue
  | .readUS_6806 x1 x2 =>
    ⟨"US:6806",[SingleDecisionsLaw.singleArticle Disputes.displayStamps.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readUS_6807 x1 x2 x3 =>
    ⟨"US:6807",[SingleDecisionsLaw.singleArticle Disputes.officerMarks.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3))]⟩
  | .readUS_6872 x =>
    ⟨"US:6872",[SingleDecisionsLaw.singleArticle Disputes.failureNotice.rule .outUS_6872
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_7102 x =>
    ⟨"US:7102",[SingleDecisionsLaw.singleArticle Disputes.singleBond.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactDisputesRule := readPlan enactDisputesPlan
theorem enactDisputes_cases (k : String) (x : EnactDisputesInput) (v : Judgments EnactDisputesValue) :
    resolve (enactDisputesRule k) x = some v ↔ permits (enactDisputesRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
