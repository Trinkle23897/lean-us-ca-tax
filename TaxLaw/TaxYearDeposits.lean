import TaxLaw.MarketEntries
import TaxLaw.ElectedPeriod
import TaxLaw.AssessmentPeriod

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
inductive PaymentClass8752 where
  | income | propertyGain | shareholderDividend | guaranteed | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure OwnerCompensation where
  kind : PaymentClass8752
  baseDeductibleOwnerIncluded : Bool
  baseCents : Nat
  earlyBaseCents : Nat
  earlyElectionCents : Nat
  deriving Repr, ToJson, FromJson
structure AnnualEntity where
  election : Accounts.Election
  -- Signed taxable items after eligible deductions, disregarding guaranteed
  -- payments, owner-level limits, credits and tax-exempt income.
  items : List Int
  salaries : List OwnerCompensation
  baseLength : Nat
  began : California.Date
  yearEnd : California.Date
  reviewed : Bool
  wasC : Option Nat := none
  priorRequired : Nat := 0
  priorRefunds : Nat := 0
  everAboveThreshold : Bool := false
  electionEnded : Bool := false
  liquidated : Bool := false
  paidTimely : Nat := 0
  willfulNoncompliance : Bool := false
  refundClaim : Option California.Date := none
  multipleElectionsThisCalendarYear : Bool := false
  deriving Repr, ToJson, FromJson
def electedBase (x : AnnualEntity) : Accounts.Base :=
  let items := x.items.sum.toNat
  let base := if x.election.entity == .s then x.wasC.getD items else items
  let payments := x.salaries.filter (fun p => p.kind == .income && p.baseDeductibleOwnerIncluded)
  ⟨x.baseLength,base,(payments.map (·.baseCents)).sum,(payments.map (·.earlyBaseCents)).sum,
   (payments.map (·.earlyElectionCents)).sum⟩
def federalYearDeposit (x : AnnualEntity) : Accounts.Payment :=
  ⟨x.election,if x.baseLength == 0 then none else some (electedBase x),x.electionEnded || x.liquidated,
    x.everAboveThreshold || x.priorRequired > 50000,x.priorRequired-x.priorRefunds,x.reviewed⟩
def refundCalendar8752 (x : AnnualEntity) (t : California.Date) :=
  let year := if (federalYearDeposit x).terminating then x.yearEnd.year else x.began.year
  Remedy.laterDate ⟨year+1,4,15⟩ (California.Statute.plusDays 90 t)
structure EntityDepositOutcome where
  account : Accounts.Account
  payBy : Option California.Date
  underpaid : Nat
  penalty : Nat
  refundPayable : Option California.Date
  endsElection : Bool
  deriving Repr, DecidableEq, ToJson
def entityDeposit8752 (x : AnnualEntity) : Option EntityDepositOutcome := do
  guard (x.began.valid2025 && x.yearEnd.valid && x.began.stamp ≤ x.yearEnd.stamp &&
    x.refundClaim.all California.Date.valid && !x.multipleElectionsThisCalendarYear &&
    x.salaries.all (fun p => p.earlyBaseCents ≤ p.baseCents))
  let t := federalYearDeposit x
  let a ← (Accounts.form t).toOption
  let late := a.extraCents-x.paidTimely
  return ⟨a,if a.fileEvenIfZero then some ⟨2026,5,15⟩ else none,late,(late+5)/10,
    if a.refundCents > 0 then x.refundClaim.map (refundCalendar8752 x) else none,
    t.terminating || (a.fileEvenIfZero && x.willfulNoncompliance)⟩
def payAfterElection : AnnualEntity :=
  { election := (Accounts.depositCase true).choice,items := [800000],baseLength := 12,
    salaries := [⟨.income,true,120000,10000,0⟩,⟨.guaranteed,true,160000,20000,0⟩],
    began := ⟨2025,10,1⟩,yearEnd := ⟨2026,9,30⟩,reviewed := true,paidTimely := 73600}
theorem deficiency8752_excludes_guaranteed :
    ((entityDeposit8752 payAfterElection).map (·.penalty)) = some 1000 ∧
    ((entityDeposit8752 payAfterElection).map (·.account.netBaseCents)) = some 220000 :=
  by decide +kernel

def section444DepositRows (x : AnnualEntity) : TradeRows :=
  let z := entityDeposit8752 x
  let p := federalYearDeposit x
  let a := Accounts.payment p
  let active := a.federal.requiredForm
  let entity := x.election.entity
  let b := electedBase x
  let ok (b : Bool) := traceIf b "Applicable"
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let amt (n : Nat) := pay true n
  let omitted (k : PaymentClass8752) := amt (((x.salaries.filter (fun t => t.kind == k)).map (·.baseCents)).sum)

  [[ok (entity == .partner || entity == .s)],
   [ok a.federal.allowed],
   [ok (p.priorAbove500 || a.tentativeCents > 50000)],
   [amt a.extraCents],
   [amt a.tentativeCents],
   [countIf active 38],
   [amt a.netBaseCents],
   [amt p.priorBalanceCents],
   [countIf active 38],
   [amt a.refundCents],
   [ok p.terminating],
   [ok x.electionEnded],
   [ok x.liquidated],
   [day (z.bind (·.refundPayable))],
   [day (if p.terminating then some ⟨x.yearEnd.year+1,4,15⟩ else some ⟨x.began.year+1,4,15⟩)],
   [dateIf (!p.terminating) x.began],
   [dateIf p.terminating x.yearEnd],
   [day (x.refundClaim.map (California.Statute.plusDays 90))],
   [amt a.netBaseCents],
   [amt a.netBaseCents],
   [pay active (DRD.ratio a.federal.defers 12 b.incomeCents)],
   [pay active (DRD.ratio a.federal.defers 12 b.applicablePaidCents-b.paymentsEarlyInBaseCents)],
   [amt b.applicablePaidCents],
   [amt b.paymentsEarlyInBaseCents],
   [countIf active a.federal.defers],
   [amt b.incomeCents],
   [pay (entity == .partner) b.incomeCents],
   [pay (entity == .s) b.incomeCents],
   [traceIf active "Disregard owner-level limitations"],
   [amt b.applicablePaidCents],
   [traceIf active "Exclude gains and dividends"],
   [omitted .propertyGain],
   [omitted .shareholderDividend],
   [countIf x.began.valid2025 100],
   [omitted .guaranteed],
   [omitted .guaranteed],
   [countIf active a.federal.defers],
   [countIf active a.federal.defers],
   [countIf active b.months],
   [ok active],
   [ok a.fileEvenIfZero],
   [amt p.priorBalanceCents],
   [amt x.priorRequired],
   [amt x.priorRefunds],
   [ok a.fileEvenIfZero],
   [day (z.bind (·.payBy))],
   [traceIf active "Tax for interest purposes. No refund interest."],
   [amt ((z.map (·.penalty)).getD 0)],
   [checkIf active "Chapter 68 assessable penalties"],
   [ok (z.any (·.endsElection))],
   [checkIf x.multipleElectionsThisCalendarYear "Special regulatory coordination"],
   [checkIf x.multipleElectionsThisCalendarYear "Special regulatory coordination"],
   [pay (b.months > 0 && b.months < 12) a.netBaseCents]]

def electedYearDepositsCalcRule (k : String) (x : AnnualEntity) : Option (Resolution EntityDepositOutcome) := do
  guard (["US:7519"].contains k)
  let r ← entityDeposit8752 x
  return .onlyWhen true r r

theorem electedYearDepositsCalc_exact (k : String) (x : AnnualEntity) (r : EntityDepositOutcome) :
    resolve (electedYearDepositsCalcRule k) x = some r ↔ permits (electedYearDepositsCalcRule k) x r :=
  prescribed_effect _ _ _

inductive ElectedYearDepositsQuestion where
  | section444Deposit (facts : AnnualEntity)
  deriving Repr, ToJson, FromJson

def electedYearDepositsPlan : ElectedYearDepositsQuestion → Plan TradeEffect
  | .section444Deposit x => ⟨"US:7519",section444DepositRows x⟩

abbrev electedYearDepositsRule := readPlan electedYearDepositsPlan
theorem electedYearDeposits_cases (k : String) (x : ElectedYearDepositsQuestion) (v : Judgments TradeEffect) :
    resolve (electedYearDepositsRule k) x = some v ↔ permits (electedYearDepositsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
