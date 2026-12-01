import TaxLaw.CheckAlternatives
import TaxLaw.AbleProgram
import TaxLaw.QualifiedDisability
import TaxLaw.Procedure

namespace TaxLaw.CheckFederalCaliforniaAccounts
open Lean StatutoryCheck

open California (Date)
open ExclusionLaw

inductive Question where
  | program (terms : DisabilityPlan) (owesFederalReport : Bool)
  | individual (proof : Disability)
  | payment (x : AbleCash)
  | annualDraw (proof : Disability) (oneAccount : Bool) (qualifiedExpenses : Nat) (amounts : Savings.Facts)
  deriving Repr, ToJson, FromJson

inductive Effect where
  | programExempt (unrelatedBusinessSection : Nat) (sameReportDueToFTB : Bool)
  | eligible (answer : Bool)
  | permittedPayment (answer : Bool)
  | draw (x : Savings.Charge)
  deriving Repr, DecidableEq, ToJson

def exempt (owed : Bool) (s : Nat) : Outcome Effect := .ordinary (.programExempt s owed)
def eligible (p : Bool × Bool) : Outcome Effect := .ordinary (.eligible p.1)
def payment (p : Bool) : Outcome Effect := .ordinary (.permittedPayment p)
def charge (p : Savings.Charge) : Outcome Effect := .ordinary (.draw p)
def needs : Outcome Effect := .needs "Check 2025 eligibility, payment and distribution records."

def owner (proof : Disability) (only : Bool) (cost : Nat) (x : Savings.Facts) : Savings.ABLE :=
  ⟨eligiblePerson proof, proof.onsetAge, proof.year, only, cost, x⟩

def account : Question → Outcome Effect
  | .program p f => liftAnswer (abilityProgram true p) (exempt f) .outside
  | .individual p => liftAnswer (olderEligibility p) eligible needs
  | .payment x => inYear x.year (liftAnswer (qualifiesCash x) payment needs)
  | .annualDraw p only cost x => liftAnswer (disabledDraw true (owner p only cost x)) charge needs

def Terms (p : DisabilityPlan) (n : Nat) : Prop :=
  n = 23731 ∧ p.requiresOneAccount ∧ p.maximumAnnualDirections < 3 ∧ p.separatesAccounts ∧
    p.forbidsLoanCollateral ∧ p.guardsStateProgramLimitIncludingPriorPrograms ∧
    p.enforcesCashAndAnnualLimits ∧ p.stateOrAgencyForEligibleQualifiedDisabilityExpenses

def Person (p : Disability) (v : Bool × Bool) : Prop :=
  p.year = 2025 ∧ v.2 = false ∧
  (v.1 = true ↔ p.onsetAge < 26 ∧ (p.entitledSSAIIorXVIForImpairment ∨ provesDisability p))

def ABLE : Question → Outcome Effect → Prop
  | .program p f, y => liftLaw (Terms p) (exempt f) .outside y
  | .individual p, y => liftLaw (Person p) eligible needs y
  | .payment x, y => thisYear x.year (liftLaw (fun v => v = true ↔ AllowedCash x) payment needs) y
  | .annualDraw p only cost x, y =>
    liftLaw (fun v => Savings.admissible (owner p only cost x) ∧ BasisAndIncome true x cost v) charge needs y

theorem account_agrees (x : Question) (y : Outcome Effect) : account x = y ↔ ABLE x y := by
  cases x with
  | program p f =>
    have h : ∀ n, abilityProgram true p = some n ↔ Terms p n := by
      intro n
      simp [exempt_subject_to, Terms]
    exact lift_agrees _ _ _ _ _ h
  | individual p => exact lift_agrees _ _ _ _ _ (short_window p)
  | payment x =>
    by_cases h : x.year = 2025
    · have field : ∀ v, qualifiesCash x = some v ↔ (v = true ↔ AllowedCash x) := by
        intro v
        simp [contributed_by, h]
      exact year_agrees _ _ _ _ (lift_agrees _ _ _ _ _ field)
    · simp [account, ABLE, inYear, thisYear, h, eq_comm]
  | annualDraw p only cost v =>
    exact lift_agrees _ _ _ _ _ (proportional_reading true (owner p only cost v))

def annual : Question :=
  .annualDraw (diagnosed 25 2025) true 4000 (remainingExpense false).annual
def calAble := rule _ account account_agrees annual

theorem age_and_distribution :
    account (.individual (diagnosed 25 2025)) = .ordinary (.eligible true) ∧
    account (.individual (diagnosed 26 2025)) = .ordinary (.eligible false) ∧
    account annual = .ordinary (.draw ⟨4000,3000,1600,400,400,10⟩) ∧
    account (.payment {(extraContribution true) with source := .from530Ad4B}) =
      .ordinary (.permittedPayment false) :=
  by decide +kernel

/-- The state amendments turn on the start of the taxable year.
    The federal first permissible deposit date is a separate test. -/
inductive Addition where | employer | general | plan
  deriving Repr, DecidableEq, ToJson

structure Fiscal where
  taxableYearStarts : Date
  taxableYearEnds : Date
  event : Date
  deriving Repr, ToJson, FromJson

def valid (x : Fiscal) :=
  x.taxableYearStarts.valid2025 && x.taxableYearEnds.valid && x.event.valid &&
    x.taxableYearStarts.stamp ≤ x.event.stamp && x.event.stamp ≤ x.taxableYearEnds.stamp &&
    x.taxableYearEnds.stamp < (Procedure.months x.taxableYearStarts 12).stamp

structure Commencement where
  provision : Addition
  federalContributionWindowReached : Bool
  exclusionUnderNewSection : Nat
  additionalTaxUnderNewSection : Nat
  copyToFTBUnderNewSection : Bool
  deriving Repr, DecidableEq, ToJson

def review : Outcome Commencement := .needs "Identify the event within a taxable year beginning in 2025."
def start (s : Addition) (x : Fiscal) :=
  if valid x && x.taxableYearStarts.stamp < 20260101 then
    .ordinary ⟨s,x.event.stamp ≥ 20260704,0,0,false⟩
  else review

theorem starts_agree (s : Addition) (x : Fiscal) (y : Outcome Commencement) :
    start s x = y ↔ (¬valid x ∧ y = review) ∨ (valid x ∧
      ((x.event.stamp < 20260704 ∧ y = .ordinary ⟨s,false,0,0,false⟩) ∨
       (20260704 ≤ x.event.stamp ∧ y = .ordinary ⟨s,true,0,0,false⟩))) := by
  have date : valid x → x.taxableYearStarts.stamp < 20260101 := by
    intro h
    simp [valid,Date.valid2025,Date.valid,Date.stamp] at h ⊢
    grind
  by_cases p : 20260704 ≤ x.event.stamp <;> simp [start, p] <;> grind

def period (day : Nat) : Fiscal := ⟨⟨2025,10,1⟩,⟨2026,9,30⟩,⟨2026,7,day⟩⟩
def introduced (s : Addition) := rule _ (start s) (starts_agree s) (period 4)

theorem separate_clocks :
    start .employer (period 3) = .ordinary ⟨.employer,false,0,0,false⟩ ∧
    start .employer (period 4) = .ordinary ⟨.employer,true,0,0,false⟩ ∧
    start .plan {period 4 with taxableYearStarts := ⟨2026,1,1⟩} = review :=
  by decide +kernel

end TaxLaw.CheckFederalCaliforniaAccounts
