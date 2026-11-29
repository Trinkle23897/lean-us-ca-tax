import TaxLaw.PaymentsAndControl
namespace TaxLaw.RetirementLaw
open Lean
open California (Date)

/-- Calendar-year service provider. Restrict the first-eligibility
    election to the part attributable to *future* services. -/
structure FirstParticipation where
  firstEligibility : Date
  postElectionServicesOnly : Bool
  deriving Repr, ToJson, FromJson

structure Performance where
  periodMonths : Nat
  lastDay : Date
  performanceBasedAndContinuousServiceVerified : Bool
  readilyAscertainable : Bool
  deriving Repr, ToJson, FromJson

structure Election where
  madeIrrevocable : Date
  yearOfServices : Nat
  firstYear : Option FirstParticipation
  performancePeriod : Option Performance
  otherTimePermittedByRegulations : Bool
  deriving Repr, ToJson, FromJson

def firstThirty (d : Date) (f : FirstParticipation) :=
  f.firstEligibility.stamp ≤ d.stamp && civilDay d ≤ civilDay f.firstEligibility+30 && f.postElectionServicesOnly

def bySixMonths (d : Date) (p : Performance) :=
  p.periodMonths ≥ 12 && p.performanceBasedAndContinuousServiceVerified && !p.readilyAscertainable &&
    (ISO.afterMonths d 6).stamp ≤ p.lastDay.stamp

def knownElection (x : Election) :=
  x.yearOfServices > 0 && x.madeIrrevocable.valid && x.firstYear.all (·.firstEligibility.valid) &&
    x.performancePeriod.all (fun p => p.lastDay.valid && (ISO.afterMonths x.madeIrrevocable 6).valid)

def timelyElection (x : Election) : Option Bool :=
  if knownElection x then
    some (x.madeIrrevocable.year < x.yearOfServices || x.otherTimePermittedByRegulations ||
          x.firstYear.any (firstThirty x.madeIrrevocable) || x.performancePeriod.any (bySixMonths x.madeIrrevocable))
  else none

def Timely (x : Election) :=
  let d := x.madeIrrevocable
  d.year < x.yearOfServices ∨ x.otherTimePermittedByRegulations ∨
  (∃ f, x.firstYear = some f ∧ f.postElectionServicesOnly ∧
         f.firstEligibility.stamp ≤ d.stamp ∧ civilDay d - civilDay f.firstEligibility ≤ 30) ∨
  (∃ p, x.performancePeriod = some p ∧ p.performanceBasedAndContinuousServiceVerified ∧
        ¬p.readilyAscertainable ∧ 12 ≤ p.periodMonths ∧ (ISO.afterMonths d 6).stamp ≤ p.lastDay.stamp)

theorem exceptions_to_prior_year (x : Election) (v : Bool) :
    timelyElection x = some v ↔ knownElection x ∧ (v = true ↔ Timely x) := by
  cases v <;> cases a : x.firstYear <;> cases b : x.performancePeriod <;>
    simp [timelyElection,Timely,firstThirty,bySixMonths,a,b] <;> grind

structure FurtherElection where
  kind : Reason
  election : Date
  effective : Date
  paymentWouldOccur : Date
  replacement : Date
  firstScheduled : Date
  coversOnePaymentIncludingAnyInstallmentsRegardedAsOne : Bool
  deriving Repr, ToJson, FromJson

def afterTwelve (x : FurtherElection) := ISO.afterMonths x.election 12
def afterFive (x : FurtherElection) := ISO.afterMonths x.paymentWouldOccur 60
def fiveYearTest (k : Reason) := k != .disability && k != .death && k != .emergency

def knowFurther (x : FurtherElection) :=
  x.coversOnePaymentIncludingAnyInstallmentsRegardedAsOne && x.kind != .unlisted &&
  [x.election,x.effective,x.paymentWouldOccur,x.replacement,afterTwelve x].all Date.valid &&
  (!fiveYearTest x.kind || (afterFive x).valid) &&
  (x.kind != .schedule || (x.firstScheduled.valid && x.firstScheduled.stamp ≤ x.paymentWouldOccur.stamp))

/-- A delay or change of form. If the payment accelerates, that
    raises a separate paragraph (3) question. -/
def validChange (x : FurtherElection) : Option Bool :=
  if knowFurther x then
    some ((afterTwelve x).stamp ≤ x.effective.stamp &&
       (!fiveYearTest x.kind || (afterFive x).stamp ≤ x.replacement.stamp) &&
       (x.kind != .schedule || (afterTwelve x).stamp ≤ x.firstScheduled.stamp))
  else none

theorem each_waiting_period (x : FurtherElection) (v : Bool) :
    validChange x = some v ↔ knowFurther x ∧
    (v = true ↔ (afterTwelve x).stamp ≤ x.effective.stamp ∧
      (x.kind ∉ [Reason.disability,.death,.emergency] → (afterFive x).stamp ≤ x.replacement.stamp) ∧
      (x.kind = .schedule → (afterTwelve x).stamp ≤ x.firstScheduled.stamp)) := by
  cases v <;> simp [validChange,fiveYearTest] <;> grind

def joinInJanuary (day : Nat) : Election :=
  ⟨⟨2025,2,day⟩,2025,some ⟨⟨2025,1,9⟩,true⟩,none,false⟩

def bonusElection (ascertained : Bool) : Election :=
  ⟨⟨2025,6,30⟩,2025,none,some ⟨12,⟨2025,12,31⟩,true,ascertained⟩,false⟩

def extendByYears (n : Nat) : FurtherElection :=
  ⟨.schedule,⟨2025,4,1⟩,⟨2026,4,1⟩,⟨2026,4,1⟩,⟨2026+n,4,1⟩,⟨2026,4,1⟩,true⟩
end TaxLaw.RetirementLaw
