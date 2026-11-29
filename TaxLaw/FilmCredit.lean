import TaxLaw.AffordableCredit

namespace TaxLaw.Incentives
open SourceReading Lean

inductive Program where
  | first | second | third | fourth
  deriving Repr, DecidableEq, ToJson, FromJson

inductive Origin where
  | feature | independent | firstRelocation | laterRelocation
  deriving Repr, DecidableEq, ToJson, FromJson

structure Production where
  typeOfWork : Origin
  qualified : Nat
  -- Audited non-duplicated amounts only, after any production spending cap.
  remoteOriginal : Nat
  localResidentRemoteWages : Nat
  qualifiedVisual : Nat
  musicInState : Nat
  daysHereBP : Nat
  budgetHereBP : Nat
  diversityAwardByCFC : Bool
  certified : Nat
  allOtherTimelyEligibilityAndIssuance : Bool
  deriving Repr, ToJson, FromJson

def stateEligible (x : Production) :=
  x.allOtherTimelyEligibilityAndIssuance && x.daysHereBP ≤ 10000 && x.budgetHereBP ≤ 10000 &&
    (x.daysHereBP ≥ 7500 || x.budgetHereBP ≥ 7500)

def filmBase (p : Program) (k : Origin) :=
  if p == .fourth then (if k == .firstRelocation then 40 else 35)
  else if k == .firstRelocation || k == .independent || (p == .first && k == .laterRelocation)
    then 25 else 20

def projectCap (p : Program) (k : Origin) : Nat :=
  match p,k with
  | .fourth,.independent => 20000000
  | _,.independent => 10000000
  | .first,.feature => 75000000
  | .fourth,_ => 120000000
  | _,_ => 100000000

def productionTest (p : Program) (x : Production) :=
  let n := min x.qualified (projectCap p x.typeOfWork)
  stateEligible x && x.remoteOriginal+x.localResidentRemoteWages+x.qualifiedVisual+x.musicInState ≤ n

def creditPreview (p : Program) (x : Production) :=
  let kind := x.typeOfWork
  let n := min x.qualified (projectCap p kind)
  let standard := kind == .feature || kind == .laterRelocation
  let effects := x.remoteOriginal+x.qualifiedVisual +
    (if p == .second then x.localResidentRemoteWages+x.musicInState else 0)
  let bonus := if standard && p != .first then 5*min effects n else 0
  let payroll := if p == .third || p == .fourth then
    (if kind == .firstRelocation then 5 else 10)*x.localResidentRemoteWages else 0
  -- §§ 17053.98.1(g) and 23698.1(g) exempt independent films
  -- with at most ten million dollars of qualified expenditures.
  let smallIndependent := kind == .independent && x.qualified ≤ 10000000
  let awarded := if p == .fourth && !smallIndependent && !x.diversityAwardByCFC then 96 else 100
  DRD.ratio awarded 10000 (n*filmBase p kind + bonus + payroll)

def filmUnder (p : Program) (x : Production) :=
  grant (min (creditPreview p x) x.certified) (some (if p == .first then 6 else 9))

def standardFilm (p : Program) := direct (productionTest p) (filmUnder p)
def motion1 : Article "CA:17053.85" := ⟨standardFilm .first⟩
def movie1 : Article "CA:23685" := ⟨motion1.rule⟩
def motion2 : Article "CA:17053.95" := ⟨standardFilm .second⟩
def movie2 : Article "CA:23695" := ⟨motion2.rule⟩

def smAssignment (assignedAndClaimed yearStart : Nat) (timelyOriginalDisregardedOwnerOrAffiliate : Bool)
    (p : Program) :=
  0 < assignedAndClaimed && yearStart ≤ 20250101 && timelyOriginalDisregardedOwnerOrAffiliate &&
    p != .fourth

def singleMember : Article "CA:23696" :=
  ⟨direct (fun q : Nat × Nat × Bool × Program =>
    smAssignment q.1 q.2.1 q.2.2.1 q.2.2.2)
    (fun _ => "disregarded status and insufficient excess alone cannot bar assignment")⟩

structure Studio where
  wholePublicWork : Bool
  prevailingContractsAndPayments : Bool
  wageAgreement : Bool
  skilledAgreement : Bool
  skilledAllTiersCertified : Bool

def construction : Article "CA:17053.99" :=
  ⟨direct (fun s : Studio => s.skilledAllTiersCertified &&
    (s.wholePublicWork || s.prevailingContractsAndPayments))
    (fun s => (!s.wholePublicWork && !s.wageAgreement, !s.skilledAgreement,
      "extra wage records and enforcement, skilled-workforce reports and penalties"))⟩

structure Sublease where
  approvedGamesLeaseAndCaliforniaAlternative : Bool
  duringTerm : Bool
  laterSeasonSameAlternativeClaimed : Bool
  stages : Nat
  durationDays : Nat

def alternativeUse (s : Sublease) :=
  (s.duringTerm || s.laterSeasonSameAlternativeClaimed,
    if !s.duringTerm && s.laterSeasonSameAlternativeClaimed then s.stages else 0,
    s.durationDays)
def laterStage : Article "CA:17053.98.3" := ⟨direct Sublease.approvedGamesLeaseAndCaliforniaAlternative alternativeUse⟩
def leasedStage : Article "CA:23698.3" := ⟨laterStage.rule⟩

structure Soundstage where
  allocationDate : California.Date
  certifiedPlanReportAndFacility : Bool
  inStageBP : Nat
  qualifyingStageWages : Nat
  commonOwnershipBP : Nat
  leaseYears : Nat
  qualifyingMaintenanceBP : Nat
  periodAllocatedBeforeFringeTest : Nat

def soundTestIn (taxYear : Nat) (s : Soundstage) :=
  s.allocationDate.valid && s.certifiedPlanReportAndFacility &&
    s.inStageBP ≥ 5000 && s.qualifyingStageWages ≥ 5000000 &&
    (taxYear ≥ 2025 || s.commonOwnershipBP > 5000 || s.leaseYears ≥ 10)

/-- Single-year illustration. Later certificate years use soundTestIn. -/
def soundTest (s : Soundstage) := soundTestIn s.allocationDate.year s
def maintenance (payBP amount : Nat) :=
  if 9000 ≤ payBP then amount else if 7500 ≤ payBP then DRD.ratio 1 2 amount else 0

def thirdTest (x : Production × Option Soundstage) :=
  match x.2 with
  | none => productionTest .third x.1
  | some s => stateEligible x.1 && soundTest s

def thirdAward (x : Production × Option Soundstage) :=
  match x.2 with
  | none => (filmBase .third x.1.typeOfWork,filmUnder .third x.1)
  | some s =>
    let allocated := maintenance s.qualifyingMaintenanceBP s.periodAllocatedBeforeFringeTest
    (filmBase (if s.allocationDate.stamp < 20250701 then .third else .fourth) x.1.typeOfWork,
      grant (min x.1.certified allocated) (some 9))

def motion3 : Article "CA:17053.98" := ⟨direct thirdTest thirdAward⟩
def movie3 : Article "CA:23698" := ⟨motion3.rule⟩

theorem stage_tiers (amount : Nat) :
    maintenance 7499 amount = 0 ∧ maintenance 7500 amount = DRD.ratio 1 2 amount ∧
    maintenance 9000 amount = amount := by simp [maintenance]

inductive RefundEdition where
  | form2025 | statutes2026
  deriving Repr, DecidableEq, ToJson, FromJson

/-- Amounts here are cents. Receipt of an edition other than the
    one attested is never inferred from certificate issue alone. -/
structure Stream where
  years : Nat
  aggregateCents : Nat
  annualCents : Nat
  forfeitedCents : Nat
  deriving DecidableEq, Repr, ToJson

def payments (edition : RefundEdition) (excessDollars : Nat) :=
  match edition with
  | .form2025 => Stream.mk 5 (90*excessDollars) (18*excessDollars) (10*excessDollars)
  | .statutes2026 => Stream.mk 2 (95*excessDollars) ((95*excessDollars+1)/2) (5*excessDollars)

theorem refund_edition (e : RefundEdition) (amount : Nat) :
    let s := payments e amount
    s.aggregateCents + s.forfeitedCents = 100*amount ∧
    (s.years = 5 ↔ e = .form2025) := by cases e <;> simp [payments] <;> omega

def fourthAward (x : Production × Nat × Bool) :=
  let n := filmUnder .fourth x.1
  if x.2.2 then
    (grant (min n.earned x.2.1) (some 0),some (payments .statutes2026 (n.earned-x.2.1)))
  else (n,none)
def motion4 : Article "CA:17053.98.1" :=
  ⟨direct (fun q : Production × Nat × Bool => productionTest .fourth q.1) fourthAward⟩
def movie4 : Article "CA:23698.1" := ⟨motion4.rule⟩

structure SalesPeriod where
  timelyIrrevocableEligibleCredit : Bool
  unclaimed : Nat
  groupAlreadyClaimedThisCalendarYear : Nat
  refundableTaxRemittedInStatutoryWindow : Nat
  offsettableTaxWithinFiveYears : Nat
  deriving Repr, ToJson, FromJson
def filmSales2025 (q : SalesPeriod) :=
  let limit := min q.unclaimed (5000000-q.groupAlreadyClaimedThisCalendarYear)
  let cash := min q.refundableTaxRemittedInStatutoryWindow limit
  let offset := min (limit-cash) q.offsettableTaxWithinFiveYears
  (cash,offset,q.unclaimed-cash-offset)
def electedSales : Article "CA:6902.5" := ⟨direct SalesPeriod.timelyIrrevocableEligibleCredit filmSales2025⟩

theorem group_sales_limit (s : SalesPeriod) :
    (filmSales2025 s).1 + (filmSales2025 s).2.1 ≤ 5000000-s.groupAlreadyClaimedThisCalendarYear := by
  dsimp [filmSales2025]; omega

end TaxLaw.Incentives
