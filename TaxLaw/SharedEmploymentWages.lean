import TaxLaw.ProjectCreditTerms
import TaxLaw.ControlledEmployers
import TaxLaw.ZoneWages

namespace TaxLaw.BusinessCreditsLaw
open Lean StateCreditLaw
open California (Date)

/-- A certified rate class. Service-year windows, §51(h) payroll basis,
    successor pay and all excluded services are verified in JobCredit. -/
def jobsWages (x : JobCredit) :=
  if admittedWork x && workRate x > 0 then wageRoom x else 0

theorem wages_same_as_5884 (x : JobCredit) (n : Nat) (h : jobCredit x = some n) :
    n = workRate x * jobsWages x := by
  unfold jobCredit at h
  unfold jobsWages
  by_cases gate : admittedWork x <;> by_cases pos : 0 < workRate x
  all_goals simp [gate,pos] at h ⊢
  all_goals grind

-- The authorized alternative in §51(d)(13)(D) concerns unemployment.
def documentedGroup (x : JobCredit) :=
  let consistent := match x.target with
    | .iva m => decide (m ≤ 18)
    | .snap _ _ m _ => decide (m ≤ 5)
    | _ => true
  let veteranMethod := match x.notice, x.target with
    | .permittedVeteranMethod, .veteran v =>
      v.unemployment != .belowFourWeeks || v.certifiedBenefits != .belowFourWeeks
    | .permittedVeteranMethod, _ => false
    | _, _ => true
  consistent && veteranMethod && workRecord x && x.wagesUsedPreviously ≤ wageLimit x.target

structure SecondFamilyPay where
  wages : List PayrollItem
  reduction482e : Nat
  prior : Nat
  deriving Repr, ToJson, FromJson

def secondServiceYear (first : JobCredit) (s : SecondFamilyPay) :=
  {first with
    secondFamilyYear := true, wagesInWindow := s.wages,
    reduction482e := s.reduction482e, wagesUsedPreviously := s.prior}

inductive Continuation where
  | sameEmployer | continues381a | sameBusinessRetainedSubstantialInterest
  deriving DecidableEq, Repr, ToJson, FromJson

/-- Zone periods in calendar 2025. Overlap is the amount actually
    used on Form 5884 within these periods. The rest of the WOTC base
    reduces the annual cap even if earned outside the zone. -/
structure ZonePay where
  sameZoneWorkAndAbode : Bool
  relatedOrDependent : Bool
  owner416 : Bool
  prohibitedFacility : Bool
  priorEmployment : Continuation
  qualifyingEmploymentDays : Nat
  disabilityTermination : Bool
  recoveredAndNoOffer : Bool
  misconductFoundByState : Bool
  farm : Option Elections.FarmAssets
  wages : Nat
  overlap : Nat
  education127 : Nat
  related267or707atTenPercentOrCommonEmployer : Bool
  qualifyingYouthProgramCost : Nat
  under19WhenIncurred : Bool
  deriving Repr, ToJson, FromJson

def residentEmployee (w : ZonePay) (total51 : Nat) : Elections.Worker :=
  ⟨w.sameZoneWorkAndAbode, w.relatedOrDependent || w.owner416 || w.prohibitedFacility,
    w.qualifyingEmploymentDays, w.disabilityTermination, w.recoveredAndNoOffer, w.misconductFoundByState,
    w.farm,w.wages,w.overlap,total51,
    if w.related267or707atTenPercentOrCommonEmployer then 0 else w.education127,
    if w.under19WhenIncurred then w.qualifyingYouthProgramCost else 0⟩

structure PaidWorker where
  workerIndex : Nat
  hiring : Option JobCredit
  familyYearTwoAlso : Option SecondFamilyPay
  zone : Option ZonePay
  deriving Repr, ToJson, FromJson

def hiringWindows (q : PaidWorker) :=
  match q.hiring with
  | none => []
  | some x => x :: (q.familyYearTwoAlso.toList.map (secondServiceYear x))

def wagesOn5884 (q : PaidWorker) := ((hiringWindows q).map jobsWages).sum
def zoneWorker (q : PaidWorker) := q.zone.map (fun z => residentEmployee z (wagesOn5884 q))
def wagesOn8844 (q : PaidWorker) := ((zoneWorker q).map Elections.wages2025).getD 0

theorem worker_zone_cap_shared (q : PaidWorker) :
    wagesOn8844 q + min 15000 (wagesOn5884 q) ≤ 15000 := by
  unfold wagesOn8844 zoneWorker
  cases q.zone with
  | none => simp; omega
  | some z => exact Elections.coordinated_wages (residentEmployee z (wagesOn5884 q))

def consistentWindows (q : PaidWorker) :=
  match q.hiring with
  | none => q.familyYearTwoAlso.isNone && q.zone.isSome
  | some x =>
    let gross := ((hiringWindows q).flatMap (fun (w : JobCredit) => w.wagesInWindow.map PayrollItem.paid)).sum
    gross ≤ x.totalPayThisYear && x.began.stamp ≤ 20251231 &&
    (q.familyYearTwoAlso.isNone || (wageLimit x.target == 10000 && !x.secondFamilyYear)) &&
    (!(x.secondFamilyYear || q.familyYearTwoAlso.isSome) || x.began.year ≤ 2024) &&
    (hiringWindows q).all documentedGroup

def consistentZone (q : PaidWorker) :=
  match q.zone with
  | none => true
  | some z =>
    let claimed := wagesOn5884 q
    z.overlap ≤ min claimed z.wages &&
    (match q.hiring with
     | none => true
     | some x =>
       z.relatedOrDependent == x.relatedOwnerTrustOrDependent &&
       claimed + z.wages - z.overlap ≤ x.totalPayThisYear)

def employeeCents (q : PaidWorker) : Option Nat := do
  guard (consistentWindows q && consistentZone q)
  let claims ← (hiringWindows q).mapM jobCredit
  return claims.sum

inductive EmployerGroup where
  | single
  | parentAndSubsidiaries (chain : Companies)
  | brotherSister (owners : Siblings)
  | combinedOrBusiness (commonControlVerified : Bool)
  deriving Repr, ToJson, FromJson

def integratedPayroll : EmployerGroup → Option Bool
  | .single => some false
  | .parentAndSubsidiaries x => parentChain true x
  | .brotherSister x => relatedBusinesses true x
  | .combinedOrBusiness q => some q

structure MemberWork where
  group : EmployerGroup
  wages5884 : Nat
  wages8844 : Nat
  deriving Repr, ToJson, FromJson

structure CrewYear where
  people : List PaidWorker
  share : Option MemberWork
  /-- Complete consolidated 2025 payroll, §51(h) and §51(f) tested
      by member, service periods and wage allocations checked. The
      claimant is taxable, pays deductible wages and has no special
      §52(c)–(e) allocations. -/
  reviewed : Bool
  deriving Repr, ToJson, FromJson

-- Exact cents through the group division. Round the member return once.
def workDollars (cents payroll part : Nat) : Option Nat := do
  if payroll == 0 then
    guard (cents == 0 && part == 0)
    return 0
  let (n,d,_) ← workShare ⟨.integratedPayroll,cents,payroll,part,false⟩
  return DRD.ratio 1 (100*d) n

def annualWorkCredits (q : CrewYear) : Option (Nat × Nat) := do
  let indices := q.people.map PaidWorker.workerIndex
  let elections := (q.people.filterMap PaidWorker.hiring).map JobCredit.electedOut
  guard (q.reviewed && indices.eraseDups.length == indices.length && elections.eraseDups.length ≤ 1)
  let cents ← q.people.mapM employeeCents
  let crew := q.people.filterMap zoneWorker
  match q.share with
  | none => return (DRD.ratio 1 100 cents.sum,Elections.credit8844 crew)
  | some g =>
    guard (integratedPayroll g.group == some true)
    let work ← workDollars cents.sum (q.people.map wagesOn5884).sum g.wages5884
    let zone := (crew.map Elections.wages2025).sum
    let resident ← workDollars (20*zone) zone g.wages8844
    return (work,resident)

def crossingZones (lag : Nat) : PaidWorker :=
  let x := opportunity 800 lag
  let z : ZonePay := ⟨true,false,false,false,.sameEmployer,90,false,false,false,none,
     11000,if lag ≤ 28 then 2000 else 0,0,false,0,false⟩
  ⟨1,some x,none,some z⟩

def streetEmployer (lag : Nat) : CrewYear := ⟨[crossingZones lag],none,true⟩
def affiliatedShop (vote : Nat) :=
  {streetEmployer 28 with share := some ⟨.parentAndSubsidiaries (twoCompanies vote),1500,4500⟩}

theorem zone_and_target_returns :
    annualWorkCredits (streetEmployer 28) = some (2400,1800) ∧
    annualWorkCredits (streetEmployer 29) = some (0,2200) ∧
    annualWorkCredits (affiliatedShop 5000) = none ∧
    annualWorkCredits (affiliatedShop 5001) = some (600,900) ∧
    annualWorkCredits ⟨[crossingZones 28,crossingZones 28],none,true⟩ = none := by decide +kernel

end TaxLaw.BusinessCreditsLaw
