import TaxLaw.AnnualPeriod

namespace TaxLaw.Accounts
open SourceReading Lean

inductive Entity where | partner | s | services | other
  deriving DecidableEq, Repr, ToJson, FromJson

structure Election where
  entity : Entity
  requiredMonth : Nat
  proposedMonth : Nat
  priorDeferralMonths : Option Nat
  electionTerminatedPreviously : Bool
  tiered : Bool
  tierAllSameYearPartnershipsOrS : Bool
  madeProperly : Bool
  deriving Repr, ToJson, FromJson

def deferral (x : Election) := (x.requiredMonth+12-x.proposedMonth)%12
def periodChoice (x : Election) :=
  x.entity != .other && x.madeProperly && !x.electionTerminatedPreviously &&
    (!x.tiered || x.tierAllSameYearPartnershipsOrS) && 0 < deferral x &&
    deferral x ≤ min 3 (x.priorDeferralMonths.getD 3)

structure Conditions where
  allowed : Bool
  defers : Nat
  requiredForm : Bool
  limit280H : Bool
  deriving Repr, ToJson, DecidableEq

def conditions (ca : Bool) (x : Election) :=
  let e := periodChoice x
  Conditions.mk e (deferral x) (e && !ca && x.entity != .services) (e && x.entity == .services)

def proper (x : Election) := 0 < x.requiredMonth && x.requiredMonth ≤ 12 &&
  0 < x.proposedMonth && x.proposedMonth ≤ 12 && !(x.priorDeferralMonths.any (· ≥ 12))
def yearElection : Article "US:444" := ⟨direct proper (conditions false)⟩
def choiceCA : Article "CA:24637" := ⟨direct proper (conditions true)⟩

theorem effects_diverge (x : Election) :
    (conditions true x).requiredForm = false ∧
    (conditions true x).limit280H = (conditions false x).limit280H := by
  simp [conditions]

/-- The two references to payments in a deferral period correspond to
    DIFFERENT years of Form 8752. All inputs and amounts here are cents. -/
structure Base where
  months : Nat
  incomeCents : Nat
  applicablePaidCents : Nat
  paymentsEarlyInBaseCents : Nat
  paymentsEarlyInElectedCents : Nat
  deriving Repr, ToJson, FromJson

structure Payment where
  choice : Election
  base : Option Base
  terminating : Bool
  priorAbove500 : Bool
  priorBalanceCents : Nat
  requiredYearAndBaseItemsReviewed : Bool
  deriving Repr, ToJson, FromJson

def netBase (defers : Nat) (b : Base) :=
  if b.months == 12 then DRD.ratio defers 12 b.incomeCents +
    (DRD.ratio defers 12 b.applicablePaidCents-b.paymentsEarlyInBaseCents)
  else DRD.ratio defers b.months (b.incomeCents+b.applicablePaidCents)-b.paymentsEarlyInElectedCents

structure Account where
  federal : Conditions
  state : Conditions
  fileEvenIfZero : Bool
  netBaseCents : Nat
  tentativeCents : Nat
  afterThresholdCents : Nat
  extraCents : Nat
  refundCents : Nat
  deriving Repr, ToJson, DecidableEq

def payment (q : Payment) :=
  let f := conditions false q.choice
  let net := if q.terminating || !f.requiredForm then 0
    else (q.base.map (netBase f.defers)).getD 0
  let tentative := DRD.ratio 38 100 net
  let desired := if tentative > 50000 || q.priorAbove500 then tentative else 0
  Account.mk f (conditions true q.choice) (f.requiredForm || q.terminating)
    net tentative desired (desired-q.priorBalanceCents) (q.priorBalanceCents-desired)

def properForm (x : Payment) :=
  proper x.choice && x.requiredYearAndBaseItemsReviewed &&
    (x.terminating || (x.base.isSome && (conditions false x.choice).requiredForm) ||
      (x.priorBalanceCents == 0 && !x.priorAbove500)) &&
    (x.priorBalanceCents == 0 || x.priorAbove500) &&
    (!x.terminating || (conditions false x.choice).requiredForm) &&
    !x.base.any (fun b => b.months == 0 || b.months > 12 || b.paymentsEarlyInBaseCents > b.applicablePaidCents)

def advance : Article "US:7519" := ⟨direct properForm payment⟩

theorem credit_or_cash (q : Payment) :
    let r := payment q
    r.afterThresholdCents + r.refundCents = q.priorBalanceCents + r.extraCents ∧
    (r.refundCents = 0 ∨ r.extraCents = 0) := by simp only [payment]; omega

def form (q : Payment) : Except String Account := do
  if !properForm q then throw "Check year of §444 election, previous balance, termination and applicable payments of each year"
  return payment q

def depositCase (above : Bool) (previous := false) : Payment :=
  let n := if above then 131582 else 131579
  ⟨⟨.partner,12,9,none,false,false,false,true⟩, some ⟨12,n*4,0,0,0⟩,
    false,previous,if previous then 72000 else 0,true⟩

theorem first_payment :
    (payment (depositCase false)).fileEvenIfZero ∧
    (payment (depositCase false)).extraCents = 0 ∧
    (payment (depositCase true)).extraCents = 50001 ∧
    (payment (depositCase false true)).refundCents = 22000 := by decide +kernel

end TaxLaw.Accounts
