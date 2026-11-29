import TaxLaw.FundTax

namespace TaxLaw.Funds
open Lean SourceReading

structure Period where
  usesCalendarYear : Bool
  reitOnOrBefore19761004 : Bool
  changingPeriod : Bool
  noActiveBusinessChangeForElection : Bool
def calendar (d : Period) :=
  (d.usesCalendarYear || (d.reitOnOrBefore19761004 && !d.changingPeriod),
   d.usesCalendarYear && d.changingPeriod && d.noActiveBusinessChangeForElection)
def calendarRule : Article "US:859" := ⟨direct (fun _ => true) calendar⟩

structure Investments where
  total : Nat
  propertyCashAndGovernment : Nat
  otherSecurities : Nat
  subsidiaries : Nat
  nonqualifiedPublicDebt : Nat
  maxIssuer : Nat
  maxVoteBP : Nat
  maxIssueValueBP : Nat
  deriving Repr, ToJson, FromJson

-- Section 70439(b) of PL 119-21 applies the 25% cap only after 2025.
def limitTRS (year : Nat) := if year ≤ 2025 then 20 else 25
def generalQuarter (year : Nat) (h : Investments) :=
  4*h.propertyCashAndGovernment ≥ 3*h.total && 4*h.otherSecurities ≤ h.total &&
    100*h.subsidiaries ≤ limitTRS year*h.total && 4*h.nonqualifiedPublicDebt ≤ h.total
def specificQuarter (i : Investments) :=
  20*i.maxIssuer ≤ i.total && i.maxVoteBP ≤ 1000 && i.maxIssueValueBP ≤ 1000
def quarterValid (h : Investments) :=
  h.total > 0 && h.propertyCashAndGovernment+h.otherSecurities ≤ h.total &&
    h.subsidiaries+h.maxIssuer ≤ h.otherSecurities &&
    h.nonqualifiedPublicDebt ≤ h.propertyCashAndGovernment &&
    h.maxVoteBP ≤ 10000 && h.maxIssueValueBP ≤ 10000

theorem effective_year (q : Investments) (h : generalQuarter 2025 q) :
    generalQuarter 2026 q := by
  simp [generalQuarter,limitTRS] at h ⊢; omega

structure Ownership where
  firstElectionYear : Bool
  daysWith100Owners : Nat
  closelyHeldAdjusted : Bool
  requiredRecordsDiligenceNoKnowledge : Bool
  deriving Repr, ToJson, FromJson

def sufficientlyHeld (o : Ownership) :=
  o.firstElectionYear || (o.daysWith100Owners ≥ 335 &&
    (!o.closelyHeldAdjusted || o.requiredRecordsDiligenceNoKnowledge))
def reelect (year : Nat) (terminated : Option Nat) (statutoryRelief : Bool) :=
  statutoryRelief || terminated.all (fun v => v+5 ≤ year)

structure RentalIncome where
  broad95 : Nat
  realEstate75 : Nat
  adjustedGross : Nat
  scheduleAndReasonableCause : Bool
  marginalNumerator : Nat
  marginalDenominator : Nat
  deriving Repr, ToJson, FromJson

def discrepancy (z : RentalIncome) :=
  max (95*z.adjustedGross - 100*z.broad95) (75*z.adjustedGross - 100*z.realEstate75)
def incomeCureCost (z : RentalIncome) :=
  DRD.ratio z.marginalNumerator (100*z.marginalDenominator) (discrepancy z)
theorem two_income_tests (w : RentalIncome) :
    discrepancy w = 0 ↔ 95*w.adjustedGross ≤ 100*w.broad95 ∧
      75*w.adjustedGross ≤ 100*w.realEstate75 := by unfold discrepancy; omega

structure Trust where
  managedSharesDomesticNotFinancialAllYearElection : Bool
  terminatedYear : Option Nat
  reelectionException : Bool
  owners : Ownership
  quarters : List Investments
  income : RentalIncome
  otherQualificationFailuresRelievedAndPenaltyPaid : Nat
  deriving Repr, ToJson, FromJson
def qualified (q : Trust) :=
  q.managedSharesDomesticNotFinancialAllYearElection &&
    reelect 2025 q.terminatedYear q.reelectionException &&
    sufficientlyHeld q.owners && (discrepancy q.income == 0 || q.income.scheduleAndReasonableCause) &&
    q.quarters.length == 4 && q.quarters.all (fun a => generalQuarter 2025 a && specificQuarter a)
def plausible (p : Trust) :=
  p.owners.daysWith100Owners ≤ 365 && p.quarters.length == 4 && p.quarters.all quarterValid &&
  p.income.broad95 ≤ p.income.adjustedGross && p.income.realEstate75 ≤ p.income.adjustedGross &&
  (discrepancy p.income == 0 || !p.income.scheduleAndReasonableCause || p.income.marginalDenominator > 0)
def reitTests : Article "US:856" := ⟨direct plausible qualified⟩
def noSeparateElection : Article "CA:24872.6" :=
  ⟨direct (fun _ => true) (fun federalStatus : Bool =>
    (federalStatus,"same election, termination and revocation; no §856(g)(5)(C) penalty"))⟩

structure Foreclosed where
  propertyAcquisitionAndGraceConditions : Bool
  electedFederal : Bool
  revoked : Bool
def eligibleForeclosure (f : Foreclosed) :=
  f.propertyAcquisitionAndGraceConditions && f.electedFederal && !f.revoked
def foreclosure : Article "CA:24872.4" := ⟨direct (fun _ => true) eligibleForeclosure⟩

structure Failure where
  failedToAscertain : Bool
  intentionalDisregard : Bool
  failedAdditionalRequirement : Bool
  acceptedCauseBase : Bool
  acceptedCauseAdditional : Bool
  deriving Repr, ToJson, FromJson
def recordsLevy (s : Failure) :=
  if s.failedToAscertain then
    let each := if s.intentionalDisregard then 50000 else 25000
    (if s.acceptedCauseBase then 0 else each) +
    (if s.failedAdditionalRequirement && !s.acceptedCauseAdditional then each else 0)
  else 0
def recordsPenalty : Article "CA:24872.7" := ⟨direct (fun _ => true) recordsLevy⟩

def assetsOwned (sub : Nat) : Investments :=
  ⟨10000000,10000000-sub,sub,sub,0,0,0,0⟩
theorem tightened_threshold :
    generalQuarter 2025 (assetsOwned 2000000) ∧
    !generalQuarter 2025 (assetsOwned 2000001) ∧
    generalQuarter 2026 (assetsOwned 2000001) ∧
    reelect 2025 (some 2020) false ∧ !reelect 2025 (some 2021) false := by decide +kernel
end TaxLaw.Funds
