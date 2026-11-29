import TaxLaw.PartContinuity
import TaxLaw.Residency

namespace TaxLaw.Conform
open SourceReading Lean

/-! §7701(b) annual tests for aliens. Separate from any finding
    about a particular interval, treaty rights, or §6013. -/
inductive Visitor where
  | diplomaticInternationalOrImmediateFamily
  | nonstudentJorQ (inCompliance paidUnder872b3 : Bool) (exemptInPriorSix : Nat)
  | studentFMJQ (inCompliance exceptionEstablished : Bool) (priorExemptYears : Nat)
  | athlete (competing primaryCharity contributesAllNet volunteersSubstantiallyAll : Bool)
  | other

def exemptDay : Visitor → Bool
  | .diplomaticInternationalOrImmediateFamily => true
  | .nonstudentJorQ follows paid prior => follows && prior < (if paid then 4 else 2)
  | .studentFMJQ follows special prior => follows && (prior < 5 || special)
  | .athlete a b c d => a && b && c && d
  | .other => false

def countDay (v : Visitor) (anyPresence medicalUnableArisingHere commutingCanadaMexico
    transitUnder24Hours foreignVesselCrewNoOtherBusiness : Bool) :=
  anyPresence && !(exemptDay v || medicalUnableArisingHere || commutingCanadaMexico ||
    transitUnder24Hours || foreignVesselCrewNoOtherBusiness)

structure Annual where
  /-- Distinct days after exclusions and required filings. -/
  thisYear : Nat
  lastYear : Nat
  twoBack : Nat
  closerConnectionAndForeignTaxHomeEstablished : Bool
  adjustmentPendingOrStepsToPermanentResidence : Bool
  lawfulPermanentResidentAnyTime : Bool
  firstYearElectionEffective : Bool
  deriving Repr, ToJson, FromJson

def sixths (d : Annual) := 6*d.thisYear + 2*d.lastYear + d.twoBack
def counted (d : Annual) := d.thisYear ≥ 31 && sixths d ≥ 1098
def closer (d : Annual) :=
  d.thisYear < 183 && d.closerConnectionAndForeignTaxHomeEstablished &&
  !d.adjustmentPendingOrStepsToPermanentResidence
def satisfies (d : Annual) := counted d && !closer d
def residentInYear (d : Annual) :=
  d.lawfulPermanentResidentAnyTime || satisfies d || d.firstYearElectionEffective

def validAnnual (x : Annual) :=
  x.thisYear ≤ 365 && x.lastYear ≤ 366 && x.twoBack ≤ 365 &&
    !(x.firstYearElectionEffective && (satisfies x || x.lawfulPermanentResidentAnyTime))

def codeDefinitions : Article "US:7701" :=
  ⟨checked validAnnual closer
    (fun x => x.lawfulPermanentResidentAnyTime || counted x || x.firstYearElectionEffective)
    (fun x => x.lawfulPermanentResidentAnyTime || x.firstYearElectionEffective)
    residentInYear (by intro x _; cases h : closer x <;> simp [residentInYear,satisfies,h])⟩

theorem independent_routes (x : Annual) :
    (183 ≤ x.thisYear → satisfies x = true) ∧
    (x.thisYear < 31 → satisfies x = false) ∧
    (x.lawfulPermanentResidentAnyTime = true → residentInYear x = true) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; have k : 1098 ≤ sixths x := by unfold sixths; omega
    have j : 31 ≤ x.thisYear := by omega
    simp [satisfies,counted,closer,k,j,Nat.not_lt.mpr h]
  · intro h; simp [satisfies,counted,Nat.not_le.mpr h]
  · intro h; simp [residentInYear,h]

/-- §7701(b)(4). Boolean day vector for 2025, already adjusted
    for exempt individuals, not the full set of §(3)(D) exclusions.
    The extra five days affect only the 75 percent test. -/
def choiceStart (days : List Bool) (offset : Nat) :=
  let tailDays := days.drop offset
  tailDays.length ≥ 31 && (tailDays.take 31).all id &&
    4*(tailDays.count true + min 5 (tailDays.count false)) ≥ 3*tailDays.length

def firstTestingDay (days : List Bool) (previousResident nowOrdinary followingPresence electedAfterTest
    revocationWithConsent : Bool) :=
  if days.length == 365 && !previousResident && !nowOrdinary && followingPresence &&
      electedAfterTest && !revocationWithConsent then
    ((List.range 335).find? (choiceStart days)).map (·+1)
  else none

theorem choices_require_next_year (days : List Bool) (p c e r : Bool) :
    firstTestingDay days p c false e r = none := by simp [firstTestingDay]

structure Territory where
  days : Annual
  california : Residency.Facts
  presumption : Residency.Presumption
  countsAndExceptionsConfirmed : Bool
  deriving Repr, ToJson, FromJson

structure ResidenceTests where
  weightedSixths : Nat
  numericallyPresent : Bool
  foreignException : Bool
  meetsFederalAnnualRule : Bool
  stateIntervalFinding : Residency.Finding
  stateIntervalResident : Option Bool
  deriving DecidableEq, Repr, ToJson

def territory (t : Territory) : Except String ResidenceTests :=
  if !validAnnual t.days || !t.countsAndExceptionsConfirmed then
    .error "Check counted calendar days, alien status, excluded categories and any elections"
  else .ok ⟨sixths t.days,counted t.days,closer t.days,residentInYear t.days,
    Residency.determine 2025 t.california, Residency.finalStatus t.presumption t.california⟩

def visit (twoBack : Nat) (connection steps : Bool) : Territory :=
  ⟨⟨120,120,twoBack,connection,steps,false,false⟩,
    ⟨.inside,false,false,some true,.none,.ordinary⟩,⟨false,false⟩,true⟩

theorem fractional_days :
    satisfies (visit 137 false false).days = false ∧
    satisfies (visit 138 false false).days = true ∧
    satisfies (visit 138 true false).days = false ∧
    satisfies (visit 138 true true).days = true := by decide +kernel

end TaxLaw.Conform
