import TaxLaw.ElectS
import TaxLaw.DistributionReturn

namespace TaxLaw.SmallFirm
open Lean SourceReading
open California (Date)
open California.Enterprise (Passive SCorporation)

def lifoRecapture (lastWasC usedLIFO : Bool) (fifo lifo : Nat) :=
  if lastWasC && usedLIFO then fifo-lifo else 0

/-- First quarter due with unextended last C return. The amount in
    hundredths of a dollar is exact for a whole-dollar tax increase. -/
def inventory : Article "US:1363" := ⟨direct
  (fun x : Bool × Bool × Nat × Nat × Nat => x.1 && x.2.1)
  (fun x => (lifoRecapture x.1 x.2.1 x.2.2.1 x.2.2.2.1,25*x.2.2.2.2))⟩

structure Limit where
  /-- For inherited C assets, the transfer date begins their own
      period. For installment sales use the sale, not receipt date. -/
  start : Date
  sold : Date
  special593 : Bool
  formerlyCOrTransferredCBasis : Bool
  unrecognizedBalance : Nat
  builtInGainsWithCarry : Nat
  recognizedBuiltInLoss : Nat
  taxableLimit : Nat
  usableCLoss : Nat
  federalPermittedCredits : Nat
  deriving Repr, FromJson, ToJson

def period (ca : Bool) (x : Limit) :=
  x.formerlyCOrTransferredCBasis && x.start.stamp ≤ x.sold.stamp &&
    (x.special593 || x.sold.stamp < (ISO.afterMonths x.start (if ca then 120 else 60)).stamp)

def cRate (ca financial : Bool) :=
  if ca then (if financial then 1084 else 884) else 2100

structure Special where
  withinPeriod : Bool
  recognized : Nat
  usedNOL : Nat
  taxable : Nat
  deferredByIncomeLimit : Nat
  imposed : Nat
  deriving DecidableEq, Repr, ToJson

def gains (ca financial : Bool) (x : Limit) :=
  let net := if period ca x then x.builtInGainsWithCarry-x.recognizedBuiltInLoss else 0
  let used := min (min net x.unrecognizedBalance) x.taxableLimit
  let after := used-x.usableCLoss
  let tax := DRD.ratio (cRate ca financial) 10000 after
  -- §1.1374-2(c) includes ties. For pre-§1.1374-10(a) pools the
  -- legacy amount is the statutory excess, subject to transition review.
  let deferred := if x.start.stamp < 19941227 ∨ used = x.taxableLimit then net-x.taxableLimit else 0
  Special.mk (period ca x) used (used-after) after deferred
    (tax-(if ca then 0 else x.federalPermittedCredits))

def gainsRule (ca : Bool) := direct (fun t : Limit × Bool =>
  t.1.start.valid && t.1.sold.valid && (ISO.afterMonths t.1.start (if ca then 120 else 60)).valid)
  (fun t => gains ca t.2 t.1)
def builtIn : Article "US:1374" := ⟨gainsRule false⟩
def builtInState : Article "CA:23809" := ⟨gainsRule true⟩

theorem limit_ties (here fin : Bool) (x : Limit) :
    let s := gains here fin x
    s.usedNOL+s.taxable = s.recognized ∧ s.recognized ≤ x.unrecognizedBalance ∧
      s.recognized ≤ x.taxableLimit ∧ s.usedNOL ≤ x.usableCLoss := by
  simp only [gains]; omega

theorem no_local_credits (fin : Bool) (x : Limit) (n : Nat) :
    gains true fin {x with federalPermittedCredits := n} = gains true fin x := rfl

/-- Amount after individual limits, aggregate limitations and any
    permitted prior carry. The third is taken once, not again on carry. -/
def fraction (fresh preSTransition alreadyReduced capacity : Nat) :=
  let third := DRD.ratio 1 3 (fresh+preSTransition)
  let usable := alreadyReduced+third
  (min usable capacity, usable-capacity, fresh+preSTransition-third)

def corporateThird : Article "CA:23803" :=
  ⟨direct (fun _ => true) (fun x : Nat × Nat × Nat × Nat =>
    fraction x.1 x.2.1 x.2.2.1 x.2.2.2)⟩

theorem not_reduced_twice (previous capacity : Nat) :
    (fraction 0 0 previous capacity).1 + (fraction 0 0 previous capacity).2.1 = previous := by
  simp [fraction,DRD.ratio]; omega

structure Investment where
  /-- Receipts and eligible net expenses after §1375 definitions,
      with §1374 items removed where required. -/
  us : Passive
  state : Passive
  grantedGoodFaithWaiverUS : Bool
  grantedWaiverCalifornia : Bool
  financial : Bool
  deriving Repr, FromJson, ToJson

def excess (p : Passive) := California.Enterprise.excessPassive p
def passiveSubject (ca : Bool) (p : Investment) :=
  (excess p.us).2 > 0 && !(if ca then p.grantedWaiverCalifornia else p.grantedGoodFaithWaiverUS)

def passiveBill (ca : Bool) (p : Investment) :=
  let z := excess (if ca then p.state else p.us)
  if passiveSubject ca p then (z.1,z.2,DRD.ratio (cRate ca p.financial) 10000 z.2)
  else (0,0,0)

def investmentTax : Article "US:1375" := ⟨direct (fun _ => true) (passiveBill false)⟩
def investmentHere : Article "CA:23811" := ⟨direct (fun _ => true) (passiveBill true)⟩

theorem zero_federal_excess (x : Investment) (h : (excess x.us).2 = 0) :
    passiveBill true x = (0,0,0) := by simp [passiveBill,passiveSubject,h]

structure SpecialYear where
  entity : SCorporation
  built : Limit
  investment : Investment

def localBill (x : SpecialYear) :=
  let w := gains true x.entity.financial x.built
  let n := passiveBill true x.investment
  let e := { x.entity with
    passive := if n.2.2 > 0 then some x.investment.state else none,
    recognizedBuiltInGain := w.taxable, builtInTaxBase := w.taxable }
  California.Enterprise.sCorporate e

def entityTax : Article "CA:23802" := ⟨direct (fun x => x.entity.financial == x.investment.financial) localBill⟩

structure ConsentDividend where
  qualifies : Bool
  stateEP : Nat
  usEP : Nat
  paidInDays : Nat
  paid : Nat
  claimInDays : Option Nat
  pending : Bool

def timelyClaim (s : ConsentDividend) :=
  s.qualifies && s.paid > 0 && s.paid ≤ s.stateEP-s.usEP &&
    s.paidInDays ≤ 90 && s.claimInDays.any (fun n => s.paidInDays ≤ n && n ≤ 120)

def relief (s : ConsentDividend) (days : Nat) :=
  (if timelyClaim s then s.paid else 0,
   s.qualifies && (days < 120 || (timelyClaim s && s.pending)), if timelyClaim s then 2 else 0)

end TaxLaw.SmallFirm
