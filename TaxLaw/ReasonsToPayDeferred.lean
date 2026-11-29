import TaxLaw.CompensationReturn
import TaxLaw.RetirementState
import TaxLaw.ReadingGroup
namespace TaxLaw.RetirementLaw
open Lean
open California (Date)

/-- Reasons for payment under §409A(a)(2). The separate rule
    against acceleration still applies to a permitted event. -/
inductive Reason where
  | separation | disability | death | schedule | companyChange | emergency | unlisted
  deriving Repr, DecidableEq, ToJson, FromJson

structure Disability where
  medicallyDeterminableAndCausesIncapacityOrPayments : Bool
  expectedDeath : Bool
  expectedContinuousMonths : Nat
  unableToPerformAnySubstantialGainfulActivity : Bool
  replacementMonthsUnderEmployerAccidentOrHealthPlan : Nat
  deemedDisabledUnderPlanPerRegulation : Bool
  deriving Repr, ToJson, FromJson

def disabled (x : Disability) :=
  x.deemedDisabledUnderPlanPerRegulation ||
    x.medicallyDeterminableAndCausesIncapacityOrPayments && (x.expectedDeath || 12 ≤ x.expectedContinuousMonths) &&
    (x.unableToPerformAnySubstantialGainfulActivity || 3 ≤ x.replacementMonthsUnderEmployerAccidentOrHealthPlan)

theorem two_disability_paths (x : Disability) (v : Bool) :
    some (disabled x) = some v ↔
    (v = true ↔ x.deemedDisabledUnderPlanPerRegulation ∨
       (x.medicallyDeterminableAndCausesIncapacityOrPayments ∧
        (x.expectedContinuousMonths ≥ 12 ∨ x.expectedDeath) ∧
        (x.unableToPerformAnySubstantialGainfulActivity ∨ x.replacementMonthsUnderEmployerAccidentOrHealthPlan ≥ 3))) := by
  rw [Option.some.injEq, Bool.eq_iff_iff]
  simp [disabled, or_comm, and_assoc, iff_comm]

inductive Hardship where
  | illnessOrAccidentOfParticipantSpouseDependentOrBeneficiary
  | casualtyLoss | comparableUnforeseeableAndBeyondControl | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure Emergency where
  reason : Hardship
  severeFinancialHardship : Bool
  need : Nat
  reimbursement : Nat
  liquidationWithoutSevereHardship : Nat
  reliefFromStoppingDeferrals : Nat
  taxesOrPenaltiesReasonablyAnticipated : Nat
  requested : Nat
  eligibleUnderPlanAndAmountsVerified : Bool
  deriving Repr, ToJson, FromJson

def alternativeRelief (x : Emergency) :=
  x.reimbursement+x.liquidationWithoutSevereHardship+x.reliefFromStoppingDeferrals

def emergencyLimit (x : Emergency) :=
  if x.severeFinancialHardship && x.reason != .other && alternativeRelief x < x.need then
    x.need - alternativeRelief x + x.taxesOrPenaltiesReasonablyAnticipated
  else 0

def checkEmergency (x : Emergency) : Option (Nat × Bool) :=
  if x.eligibleUnderPlanAndAmountsVerified && 0 < x.requested then
    some (emergencyLimit x, decide (x.requested ≤ emergencyLimit x))
  else none

theorem only_unrelieved_part (x : Emergency) (v : Nat × Bool) :
    checkEmergency x = some v ↔
      x.eligibleUnderPlanAndAmountsVerified ∧ x.requested > 0 ∧ v.1 = emergencyLimit x ∧
      (v.2 ↔ x.severeFinancialHardship ∧ x.reason ≠ .other ∧ alternativeRelief x < x.need ∧
             x.requested + alternativeRelief x ≤ x.need + x.taxesOrPenaltiesReasonablyAnticipated) := by
  obtain ⟨n,b⟩ := v
  cases b <;> simp [checkEmergency,emergencyLimit] <;> grind

structure Separation where
  separated : Date
  keyEmployee416iIgnoringParagraph5 : Bool
  publicCorporation : Bool
  earlierDeath : Option Date
  deriving Repr, ToJson, FromJson

def specified (s : Separation) := s.keyEmployee416iIgnoringParagraph5 && s.publicCorporation
def delayedUntil (s : Separation) := ISO.afterMonths s.separated 6

def releaseDate (s : Separation) : Option Date :=
  if !s.separated.valid || !s.earlierDeath.all (fun d => d.valid && s.separated.stamp ≤ d.stamp) then none
  else if !specified s then some s.separated
  else
    let z := delayedUntil s
    if !z.valid then none
    else some (if (s.earlierDeath.getD z).stamp < z.stamp then s.earlierDeath.getD z else z)

def Release (s : Separation) (d : Date) :=
  s.separated.valid ∧ (∀ z, s.earlierDeath = some z → z.valid ∧ s.separated.stamp ≤ z.stamp) ∧
  if s.keyEmployee416iIgnoringParagraph5 ∧ s.publicCorporation then
    (delayedUntil s).valid ∧
    ((s.earlierDeath = some d ∧ d.stamp < (delayedUntil s).stamp) ∨
     (d = delayedUntil s ∧ ∀ z, s.earlierDeath = some z → d.stamp ≤ z.stamp))
  else d = s.separated

theorem death_or_six_months (s : Separation) (d : Date) :
    releaseDate s = some d ↔ Release s d := by
  cases h : s.earlierDeath <;> simp [releaseDate, Release, specified, h] <;> grind

def largeExpense (n : Nat) : Emergency := ⟨.casualtyLoss,true,11000,4000,700,900,1600,n,true⟩
def keyOfficer (d : Option Date) : Separation := ⟨⟨2025,1,15⟩,true,true,d⟩
end TaxLaw.RetirementLaw
