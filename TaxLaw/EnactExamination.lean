import TaxLaw.StatuteResult
import TaxLaw.TaxAdministration

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactExaminationInput where
  | readUS_7510 («specifiedDutyFreePrivilege» : Bool) («taxableDomesticUSSupplies» : Bool)
  deriving Repr, ToJson, FromJson

inductive EnactExaminationValue where
  | instruction (value : SourceReading.Decision (String))
  deriving Repr, ToJson, DecidableEq

def enactExaminationPlan : EnactExaminationInput → Plan EnactExaminationValue
  | .readUS_7510 x1 x2 =>
    ⟨"US:7510",[SingleDecisionsLaw.singleArticle Examination.officialPurchase.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩

def enactExaminationRule := readPlan enactExaminationPlan
theorem enactExamination_cases (k : String) (x : EnactExaminationInput) (v : Judgments EnactExaminationValue) :
    resolve (enactExaminationRule k) x = some v ↔ permits (enactExaminationRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
