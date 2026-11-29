import TaxLaw.AllocationOfDepletion
namespace TaxLaw.MinimumLaw
open Lean
inductive Reference where
  | circulation173 | research174a | domestic174Aa | drilling263c | mine616a | explore617a | other
  deriving DecidableEq,Repr,ToJson,FromJson

structure Election59 where
  authority : Reference
  wouldBeDeductibleInYearPaidIgnoring291 : Bool
  validElectionByClaimant : Bool
  revokedWithPermission : Bool
  deriving Repr,ToJson,FromJson

inductive Duration where
  | noElection | threeTaxYears | tenTaxYears | sixtyMonths
  deriving DecidableEq,Repr,ToJson

def acceptedCosts (older : Bool) : List Reference :=
  [.circulation173, if older then .research174a else .domestic174Aa,
   .drilling263c, .mine616a, .explore617a]

def period59 (older : Bool) (x : Election59) : Duration :=
  if !x.wouldBeDeductibleInYearPaidIgnoring291 || !x.validElectionByClaimant || x.revokedWithPermission ||
      !(acceptedCosts older).contains x.authority then .noElection
  else if x.authority == .circulation173 then .threeTaxYears
  else if x.authority == .drilling263c then .sixtyMonths
  else .tenTaxYears

def Timings (old : Bool) (x : Election59) (v : Duration) :=
  let effective := x.wouldBeDeductibleInYearPaidIgnoring291 ∧ x.validElectionByClaimant ∧ ¬x.revokedWithPermission
  (v = .threeTaxYears ↔ effective ∧ x.authority = .circulation173) ∧
  (v = .sixtyMonths ↔ effective ∧ x.authority = .drilling263c) ∧
  (v = .tenTaxYears ↔ effective ∧ (x.authority = .mine616a ∨ x.authority = .explore617a ∨
     (old ∧ x.authority = .research174a) ∨ (¬old ∧ x.authority = .domestic174Aa)))

theorem research_reference (old : Bool) (x : Election59) (v : Duration) :
    some (period59 old x) = some v ↔ Timings old x v := by
  cases v <;> cases old <;> simp [period59,Timings,acceptedCosts] <;> grind

def excluded59 (p : WhereAndWhat) :=
  prohibited (.corporateCA,.foreignCredit59a) p || prohibited (.corporateCA,.possessions59b) p

theorem neither_foreign_rule (p : WhereAndWhat) (v : Bool) :
    some (excluded59 p) = some v ↔
      (v = true ↔ p.1 = .corporateCA ∧ p.2 ∈ [Subject.foreignCredit59a,.possessions59b]) := by
  obtain ⟨k,s⟩ := p
  rw [Option.some.injEq,Bool.eq_iff_iff]
  simp [excluded59,prohibited]
  grind
end TaxLaw.MinimumLaw
