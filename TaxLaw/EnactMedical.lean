import TaxLaw.StatuteResult
import TaxLaw.HealthAccounts
import TaxLaw.IndividualRules
import TaxLaw.TreatmentExpenses

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactMedicalInput where
  | readCA_17241 («input» : Nat × Nat × Int)
  | readCA_24343_3 («input» : Bool × TaxLaw.Date)
  deriving Repr, ToJson, FromJson

inductive EnactMedicalValue where
  | amountOrCount (value : SourceReading.Decision (Nat))
  deriving Repr, ToJson, DecidableEq

def enactMedicalPlan : EnactMedicalInput → Plan EnactMedicalValue
  | .readCA_17241 x =>
    ⟨"17241",[SingleDecisionsLaw.singleArticle Medical.oldFloor.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_24343_3 x =>
    ⟨"24343.3",[SingleDecisionsLaw.singleArticle Medical.employerYear.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactMedicalRule := readPlan enactMedicalPlan
theorem enactMedical_cases (k : String) (x : EnactMedicalInput) (v : Judgments EnactMedicalValue) :
    resolve (enactMedicalRule k) x = some v ↔ permits (enactMedicalRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
