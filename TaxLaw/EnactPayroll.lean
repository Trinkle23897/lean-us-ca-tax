import TaxLaw.StatuteFormats
import TaxLaw.EmployerRecords

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactPayrollInput where
  | readUS_6674 («input» : TaxLaw.Payroll.Lapse)
  | readUS_7204 («input» : TaxLaw.Payroll.Lapse)
  deriving Repr, ToJson, FromJson

inductive EnactPayrollValue where
  | amountOrCount (value : SourceReading.Decision (Nat))
  | outUS_7204 (value : SourceReading.Decision (String × Nat × Nat × String))
  deriving Repr, ToJson, DecidableEq

def enactPayrollPlan : EnactPayrollInput → Plan EnactPayrollValue
  | .readUS_6674 x =>
    ⟨"US:6674",[SingleDecisionsLaw.singleArticle Payroll.assessCivil.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_7204 x =>
    ⟨"US:7204",[SingleDecisionsLaw.singleArticle Payroll.criminalEnvelope.rule .outUS_7204
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactPayrollRule := readPlan enactPayrollPlan
theorem enactPayroll_cases (k : String) (x : EnactPayrollInput) (v : Judgments EnactPayrollValue) :
    resolve (enactPayrollRule k) x = some v ↔ permits (enactPayrollRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
