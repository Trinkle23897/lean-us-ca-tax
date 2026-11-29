import TaxLaw.HiringCredits

namespace TaxLaw.Incentives
open SourceReading Lean

inductive Sector where
  | industrial | ordinary | restricted | alwaysExcluded
  deriving DecidableEq, Repr, ToJson, FromJson

/-- FT equivalent in units of 1/26,000 of a person, the l.c.m. of
    2,000 hours and 52 weeks. Include *all* full-time CA employees. -/
structure FT where
  whole : Nat
  hourly : List Nat := []
  salaried : List Nat := []
  deriving Repr, ToJson, FromJson

def unitsFT (p : FT) :=
  p.whole*26000 + 13*(p.hourly.map (min 2000)).sum + 500*(p.salaried.map (min 52)).sum

inductive Qualification where
  | unemployedSixMonths (completedDegreeUnder12Months : Bool)
  | veteranLastTwelve | previousEarnedIncomeCredit | felony | assistance | other
  deriving Repr, ToJson, FromJson

def qualifiedGroup : Qualification → Bool
  | .unemployedSixMonths b => !b
  | .other => false
  | _ => true

structure WorkPeriod where
  payRateCents : Nat
  hours : Nat
  hoursInside : Nat
  deriving Repr, ToJson, FromJson

structure NewHire where
  target : Qualification
  reservedOnTime : Bool
  conditionsAtHireAndAnnualCertification : Bool
  fullTimeFirstSixtyMonths : Bool
  periods : List WorkPeriod
  deriving Repr, ToJson, FromJson

def qualifiesNEC (industrial : Bool) (w : NewHire) :=
  let totalHours := (w.periods.map WorkPeriod.hours).sum
  let inside := (w.periods.map WorkPeriod.hoursInside).sum
  qualifiedGroup w.target && w.conditionsAtHireAndAnnualCertification && w.reservedOnTime &&
    w.fullTimeFirstSixtyMonths && 0 < totalHours && (industrial || totalHours ≤ 2*inside)

def wageBand (special : Bool) (pay : Nat) :=
  min 5775 pay - (if special then 1650 else 2475)
def newCents (industrial : Bool) (w : NewHire) :=
  (w.periods.map fun p =>
    wageBand industrial p.payRateCents * (if industrial then p.hours else p.hoursInside)).sum

theorem capped_not_disqualified (pay : Nat) (h : 5775 ≤ pay) :
    wageBand false pay = 3300 ∧ wageBand true pay = 4125 := by
  simp [wageBand,Nat.min_eq_left h]

structure NewJobs where
  category : Sector
  previousCAReceiptsNet : Nat
  movedWithoutComparableOffers : Bool
  baseYear : FT
  currentYear : FT
  tcrHires : List NewHire
  groupSectorAll2025WagesLocationsAndTimelyOriginalConfirmed : Bool
  deriving Repr, ToJson, FromJson

def allowableBusiness (s : Sector) (receipts : Nat) (moved : Bool) :=
  s != .alwaysExcluded &&
    (receipts < 2000000 || (s != .restricted && (s == .industrial || !moved)))

def jobBasis (x : NewJobs) :=
  x.groupSectorAll2025WagesLocationsAndTimelyOriginalConfirmed &&
    x.tcrHires.all (fun p => p.periods.all (fun a => a.hoursInside ≤ a.hours))

structure Increased where
  qualifiedEmployees : Nat
  netFTE10000 : Nat
  applicableBP : Nat
  preliminary : Nat
  credit : Allowed
  deriving DecidableEq, Repr, ToJson

def percentage (netBP workers : Nat) :=
  if workers == 0 then 0 else min 10000 (DRD.ratio 1 workers netBP)

def increased (x : NewJobs) :=
  let industrial := x.category == .industrial
  let ok := allowableBusiness x.category x.previousCAReceiptsNet x.movedWithoutComparableOffers
  let hires := if ok then x.tcrHires.filter (qualifiesNEC industrial) else []
  let growth := DRD.ratio 10000 26000 (unitsFT x.currentYear-unitsFT x.baseYear)
  let p := percentage growth hires.length
  let before := DRD.ratio 35 10000 (hires.map (newCents industrial)).sum
  Increased.mk hires.length growth p before (grant (DRD.ratio p 10000 before) (some 5))

inductive Termination where
  | voluntary | misconduct | substantialReduction | seasonalRehire
  | disability (recoveredWithinPeriod offeredReemployment : Bool)
  | replaced (netMoreEmployees netMoreHours : Bool)
  | changedForm (continues substantialInterest : Bool)
  | other
  deriving Repr, ToJson, FromJson

def jobException : Termination → Bool
  | .other => false
  | .disability recovered offered => !recovered || offered
  | .replaced n h | .changedForm n h => n && h
  | _ => true

structure Separation where
  event : Termination
  serviceMonthsCompleted : Nat
  totalAttributedAllowedIncludingThisYear : Nat
  deriving Repr, ToJson, FromJson

def additionalTax (q : Separation) :=
  if q.serviceMonthsCompleted < 36 && !jobException q.event
    then q.totalAttributedAllowedIncludingThisYear else 0

def employment := direct (fun q : NewJobs × List Separation => jobBasis q.1)
    (fun x => (increased x.1,(x.2.map additionalTax).sum))
def newPersonal : Article "CA:17053.73" := ⟨employment⟩
def newCorp : Article "CA:23626" := ⟨employment⟩

theorem recovery_changes_result (n months : Nat) (h : months < 36) :
    additionalTax ⟨.disability false false,months,n⟩ = 0 ∧
    additionalTax ⟨.disability true false,months,n⟩ = n ∧
    additionalTax ⟨.disability true true,months,n⟩ = 0 := by simp [additionalTax,jobException,h]

structure CompanyNEC where
  jobs : NewJobs
  profitBeforeCA : Nat
  soleOrdinaryCNoGroupRecaptureOrOtherAdjustments : Bool
  deriving Repr, FromJson, ToJson
structure EmploymentResult where
  hiring : Increased
  outcome : Applied
  deriving Repr, ToJson

def applyNEC (x : CompanyNEC) : Except String EmploymentResult := do
  if !jobBasis x.jobs || x.profitBeforeCA > 10000000 ||
      !x.soleOrdinaryCNoGroupRecaptureOrOtherAdjustments then
    throw "2025 NEC requires complete FT totals, qualified wages, no pilot area, timely reservations, no recapture, a separate C corporation"
  let j := increased x.jobs
  let tax ← oneCompany "23626" x.profitBeforeCA x.profitBeforeCA 0 j.credit.earned
  return ⟨j,tax⟩

def abc (ft : Nat) (industrial := false) : CompanyNEC :=
  let first : WorkPeriod := if industrial then ⟨1750,1000,0⟩ else ⟨2575,1000,1000⟩
  let last := {first with payRateCents := first.payRateCents+100}
  let a : NewHire := ⟨.veteranLastTwelve,true,true,true,[first,last]⟩
  let b := {a with periods := [if industrial then first else last]}
  ⟨⟨if industrial then .industrial else .ordinary,5000000,false,
    {whole := if industrial then 0 else 100},{whole := ft},[a,b],true⟩,120000,true⟩

theorem four_booklet_results :
    (increased (abc 108).jobs).credit.earned = 1750 ∧
    (increased (abc 101).jobs).credit.earned = 875 ∧
    (increased (abc 98).jobs).credit.earned = 0 ∧
    (increased (abc 5 true).jobs).credit.earned = 1400 := by decide +kernel

end TaxLaw.Incentives
