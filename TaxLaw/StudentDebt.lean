import TaxLaw.DebtAttributes

namespace TaxLaw.Cancellation
open SourceReading Lean

inductive Loan
  | expressPostsecondaryGovernmentOrEligibleSchool
  | privateEducation140 (educationLoan : Bool)
  | eligibleEducationAssistanceAgreement
  | charitableRefinancingUnderServiceProgram
  | other
  deriving DecidableEq, Repr, FromJson, ToJson

inductive Repayment
  | incomeBased1098e | incomeContingent1087ee | other
  deriving DecidableEq, Repr, FromJson, ToJson

structure Student where
  lender : Loan
  disallowedForServicesToSchoolOrPrivateLender : Bool := false
  qualified108f2 : Bool := false
  byContractSpecifiedTimeProfessionBroadEmployers : Bool := false
  disallowedService108f3 : Bool := false
  qualifiedHealthProgram : Bool := false
  educationSecretary : Repayment := .other
  /-- A loan made pursuant to the CSU Forgivable Loan Program. -/
  stateUniversityForgivable : Bool := false
  /-- Both the §108(f)(5) class of loan and ground of discharge verified. -/
  qualifyingDeathOrTotalPermanentDisability : Bool := false
  validEmploymentSSNOnReturn : Bool := false
  deriving Repr, FromJson, ToJson

def specialARPA (year : Nat) (x : Student) : Bool :=
  2021 ≤ year && year ≤ 2025 && !x.disallowedForServicesToSchoolOrPrivateLender &&
    x.lender != .other && x.lender != .privateEducation140 false

def separateCA (year : Nat) : Repayment → Bool
  | .incomeBased1098e => year ≥ 2014
  | .incomeContingent1087ee => 2017 ≤ year && year < 2022
  | .other => false

def qualifyingService (ca : Bool) (x : Student) :=
  (x.qualified108f2 || (ca && x.stateUniversityForgivable)) &&
    x.byContractSpecifiedTimeProfessionBroadEmployers && !x.disallowedService108f3

/-- The snapshot §108(f)(5) is the text **after** the change effective
    for discharges after 2025. In 2025 apply ARPA §9675 instead. -/
def schoolWindow (ca : Bool) (year : Nat) (x : Student) :=
  specialARPA year x ||
  (x.qualifyingDeathOrTotalPermanentDisability &&
    (((if ca then 2019 else 2018) ≤ year && year ≤ 2020) ||
     (year ≥ 2026 && (ca || x.validEmploymentSSNOnReturn))))

def loanException (ca : Bool) (year : Nat) (x : Student) :=
  schoolWindow ca year x || qualifyingService ca x || x.qualifiedHealthProgram ||
  (ca && separateCA year x.educationSecretary)

def school108 : Article "CA:17144.8" :=
  ⟨direct (fun v : Nat × Student => decide (v.1 ≥ 2019))
    (fun v => schoolWindow true v.1 v.2)⟩
def educationSecretary : Article "CA:17132.11" :=
  ⟨direct (fun v : Nat × Repayment => separateCA v.1 v.2) (fun _ => true)⟩
def campusProgram : Article "CA:17134" := ⟨direct Student.stateUniversityForgivable
  (fun x => (true,qualifyingService true x))⟩

theorem loan_change :
    let s : Student := {lender := .privateEducation140 true}
    specialARPA 2025 s ∧ loanException false 2026 s = false ∧
    loanException false 2026 {s with qualifyingDeathOrTotalPermanentDisability := true} = false ∧
    loanException false 2026 {s with
      qualifyingDeathOrTotalPermanentDisability := true,
      validEmploymentSSNOnReturn := true} = true ∧
    specialARPA 2025 {s with disallowedForServicesToSchoolOrPrivateLender := true} = false :=
  by decide +kernel

end TaxLaw.Cancellation
