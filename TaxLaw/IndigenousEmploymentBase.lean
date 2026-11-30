import TaxLaw.EndedEmploymentCredits
import TaxLaw.Options

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open California (Date)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive JobEnd where
  | involuntary | voluntary | stateMisconductFinding
  | disabled (recoveredWithinYear offeredReemployment : Bool)
  | acquisition381a (continued : Bool)
  | formChange (continued interestRetained : Bool)
  deriving Repr, DecidableEq, ToJson, FromJson

def protectedJobEnd : JobEnd → Bool
  | .involuntary => false
  | .voluntary | .stateMisconductFinding => true
  | .disabled healed offer => !healed || offer
  | .acquisition381a continued => continued
  | .formChange continued interest => continued && interest

-- A grouped employee has one annual cap, but §45A(c)(4)'s trade-or-business
-- fraction is tested at each actual employer before aggregation.
structure TribalService where
  recognizedEnrolledMemberOrSpouse : Bool
  substantiallyAllOnReservation : Bool
  principalHomeOnOrNearSameReservation : Bool
  allWagesAtThisEmployer : Nat
  tradeOrBusinessWagesAtThisEmployer : Nat
  barredRelatedParty51i : Bool
  fivePercentOwner : Bool
  gamingActivityOrBuilding : Bool
  wages51AfterOtherOverlaps : Nat
  wagesInFirstYear : Nat
  wagesInSecondYear : Nat
  firstYearWotcUsed : Bool
  incentive51e1AUsed : Bool
  insuranceCost : Nat
  bySalaryReduction : Nat
  deriving Repr, ToJson, FromJson

def qualifiedTribalService (p : TribalService) :=
  p.recognizedEnrolledMemberOrSpouse && p.substantiallyAllOnReservation &&
    p.principalHomeOnOrNearSameReservation &&
    p.allWagesAtThisEmployer < 2*p.tradeOrBusinessWagesAtThisEmployer &&
    !(p.barredRelatedParty51i || p.fivePercentOwner || p.gamingActivityOrBuilding)
def barredWages (p : TribalService) :=
  if p.incentive51e1AUsed then p.wagesInFirstYear+p.wagesInSecondYear
  else if p.firstYearWotcUsed then p.wagesInFirstYear else 0

structure TribalJob where
  aggregateAnnualWageRate : Nat
  services : List TribalService
  started : Date
  endedDuringYear : Option (Date × JobEnd)
  previouslyAllowedCredit38 : Nat
  deriving Repr, ToJson, FromJson

def jobKnown (j : TribalJob) :=
  j.started.valid &&
    j.endedDuringYear.all (fun (d,_) => d.valid && j.started.stamp ≤ d.stamp && (ISO.afterMonths j.started 12).valid) &&
    j.services.all (fun p => p.tradeOrBusinessWagesAtThisEmployer ≤ p.allWagesAtThisEmployer &&
      p.wagesInFirstYear+p.wagesInSecondYear ≤ p.wages51AfterOtherOverlaps &&
      p.bySalaryReduction ≤ p.insuranceCost)
def earlyEnd (j : TribalJob) :=
  j.endedDuringYear.any fun (d,_) => d.stamp < (ISO.afterMonths j.started 12).stamp
def recaptureJob (j : TribalJob) :=
  earlyEnd j && j.endedDuringYear.any (fun (_,s) => !protectedJobEnd s)
def keptServices (limit : Nat) (j : TribalJob) :=
  if recaptureJob j || limit < j.aggregateAnnualWageRate then []
  else j.services.filter qualifiedTribalService
def coveredWages (ps : List TribalService) :=
  (ps.map fun p => p.wages51AfterOtherOverlaps-barredWages p).sum
def insurance (ps : List TribalService) :=
  (ps.map fun p => p.insuranceCost-p.bySalaryReduction).sum
def employmentBase (limit : Nat) (j : TribalJob) :=
  let ps := keptServices limit j
  min 20000 (coveredWages ps+insurance ps)
def jobTax (j : TribalJob) := if recaptureJob j then j.previouslyAllowedCredit38 else 0

theorem termination_recomputes_both_years (j : TribalJob) (limit : Nat) (early : recaptureJob j) :
    employmentBase limit j = 0 ∧ jobTax j = j.previouslyAllowedCredit38 := by
  simp [employmentBase,keptServices,coveredWages,insurance,jobTax,early]

structure TribalEmployer where
  originYearBegan : Nat
  indexedWageThreshold : Nat
  currentGroupedJobs : List TribalJob
  /-- Eligible §45A costs by employee, including predecessors, for 1993. -/
  costs1993 : List Nat
  shortYearDays : Option Nat
  memberQualifiedCosts : Nat
  groupingPriorAmountsAndOtherCreditExclusionsVerified : Bool
  deriving Repr, ToJson, FromJson

def tribalPeriod (x : TribalEmployer) := 1994 ≤ x.originYearBegan && x.originYearBegan ≤ 2021
def currentTribalBase (x : TribalEmployer) :=
  (x.currentGroupedJobs.map (employmentBase x.indexedWageThreshold)).sum
def previousTribalBase (x : TribalEmployer) :=
  x.shortYearDays.getD 365 * (x.costs1993.map (min 20000)).sum
def tribalKnown (x : TribalEmployer) :=
  x.groupingPriorAmountsAndOtherCreditExclusionsVerified && x.currentGroupedJobs.all jobKnown &&
    x.shortYearDays.all (fun n => 0 < n && n ≤ 365) &&
    x.memberQualifiedCosts ≤ currentTribalBase x &&
    (x.originYearBegan != 2021 || x.indexedWageThreshold == 50000)
def tribalCredit (x : TribalEmployer) :=
  if tribalPeriod x then 365*currentTribalBase x-previousTribalBase x else 0

theorem post_2021_no_new_credit (x : TribalEmployer) (later : x.originYearBegan > 2021) :
    tribalCredit x = 0 := by simp [tribalCredit,tribalPeriod,Nat.not_le.mpr later]

def tribalRows (x : TribalEmployer) : CreditRows :=
  let period := tribalPeriod x
  let known := tribalKnown x
  let active := known && period
  let jobs := x.currentGroupedJobs
  let raw := (jobs.map TribalJob.services).flatten
  let kept := (jobs.map (keptServices x.indexedWageThreshold)).flatten
  let trigger := fun (pred : TribalService → Bool) => active && raw.any pred
  let ended := fun (cause : JobEnd) =>
    active && jobs.any (fun j => earlyEnd j && j.endedDuringYear.any (·.2 == cause))
  let disability := ended (.disabled false false) || ended (.disabled false true) || ended (.disabled true true)
  let transfer := ended (.acquisition381a true) || ended (.formChange true true)
  let reversal := active && jobs.any recaptureJob
  let gross := currentTribalBase x
  let tax := tribalCredit x
  [[clause known (¬period) (.fractionalDollars tax (365*5)),
    clause (period && !known) False (.review "Confirm original-year rates, overlapping credits, payroll periods and group membership.")],
   [money active gross],
   [money active (coveredWages kept)],
   [money active (insurance kept)],
   [fractional active (previousTribalBase x) 365],
   [note active "Determine both components before the joint annual cap."],
   [money active (coveredWages kept)],
   [money active (kept.map barredWages).sum, note active "Exclude the full affected one or two years of wages under §51."],
   [money active (insurance kept)],
   [money active (kept.map TribalService.bySalaryReduction).sum],
   [money active 20000],
   [note active "Employee tests by period and year."],
   [clause active False (.count kept.length)],
   [note (trigger (·.recognizedEnrolledMemberOrSpouse)) "Enrolled member or spouse."],
   [note (trigger (·.substantiallyAllOnReservation)) "Qualifying service location."],
   [note (trigger (·.principalHomeOnOrNearSameReservation)) "Home on or near the same reservation."],
   [note (active && jobs.any (·.aggregateAnnualWageRate > x.indexedWageThreshold)) "Exclude the employee for the year."],
   [money active x.indexedWageThreshold],
   [note (trigger (fun p => 2*p.tradeOrBusinessWagesAtThisEmployer > p.allWagesAtThisEmployer))
     "Strict majority of wages from trade or business determined before aggregation."],
   [note active "Apply the statutory employee exclusions."],
   [note (trigger (·.barredRelatedParty51i)) "Related party exclusion."],
   [note (trigger (·.fivePercentOwner)) "Ownership exclusion."],
   [note (trigger (·.gamingActivityOrBuilding)) "Gaming or shared premises exclusion."],
   [note active "Require federal tribal recognition, including covered Alaska Native entities."],
   [note active "Use §168(j)(6) reservation definition."],
   [note reversal "Employer termination before first anniversary."],
   [money reversal 0],
   [money reversal (jobs.map jobTax).sum],
   [note reversal "Adjust §39 carrybacks and carryovers."],
   [note (disability || ended .voluntary || ended .stateMisconductFinding) "No early-termination recapture for protected separation."],
   [note (ended .voluntary) "Voluntary departure."],
   [note disability "Disabled before anniversary. If recovered within the period, reemployment offered."],
   [note (ended .stateMisconductFinding) "State unemployment-law misconduct finding."],
   [note transfer "Employment continues."],
   [note (ended (.acquisition381a true)) "Continued with acquiring corporation."],
   [note (ended (.formChange true true)) "Continued after form change with substantial interest retained."],
   [note reversal "Exclude the tax increase from specified calculations."],
   [note reversal "Exclude from other credit calculations."],
   [note reversal "Exclude from §55 minimum-tax calculation."],
   [note active "Apply other computation rules."],
   [note active "Wages under §51."],
   [note active "Combine §52(a) and (b) employers."],
   [fractional (active && gross>0) (x.memberQualifiedCosts*tax) (365*5*gross)],
   [note active "Apply rules analogous to §§51(k), 52(c), (d) and (e)."],
   [note active "Use enactment-date law for references outside this title."],
   [fractional (active && x.shortYearDays.isSome) (previousTribalBase x) 365],
   [money (x.originYearBegan > 2021) 0]]

def tribalHistory (year : Nat) : TribalEmployer :=
  let s := TribalService.mk true true true 18000 18000 false false false
    18000 18000 0 false false 7000 3000
  ⟨year,50000,[⟨18000,[s],⟨year,1,10⟩,none,0⟩],[7000],none,20000,true⟩

theorem tribal_cap_and_base :
    tribalKnown (tribalHistory 2021) ∧ tribalCredit (tribalHistory 2021) = 2600*365*5 ∧
    protectedJobEnd (.disabled true false) = false := by decide +kernel

inductive HistoricalJobs where
  | tribalWages (facts : TribalEmployer)
  | rescueTraining (facts : MineEmployer)
  | farmProtection (facts : FarmBusiness)
  deriving Repr, ToJson, FromJson

def historicalPayrollPlan : HistoricalJobs → Plan CreditEffect
  | .tribalWages x => ⟨"US:45A",tribalRows x⟩
  | .rescueTraining x => ⟨"US:45N",mineRows x⟩
  | .farmProtection x => ⟨"US:45O",farmRows x⟩

abbrev historicalPayrollRule := readPlan historicalPayrollPlan
theorem historicalPayroll_cases (k : String) (x : HistoricalJobs) (v : Judgments CreditEffect) :
    resolve (historicalPayrollRule k) x = some v ↔ permits (historicalPayrollRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
