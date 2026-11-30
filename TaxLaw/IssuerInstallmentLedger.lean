import TaxLaw.CompanyPayments
import TaxLaw.CompanyStateContacts

namespace TaxLaw.CorporateEarningsLaw
open Lean
open California (Date)
open Advance (Entity)
open Payments (Four)
deriving instance Repr, ToJson, FromJson for Advance.Entity, Advance.Periods, Advance.TaxBase

def quarterNumbers : List (Fin 4) := [0,1,2,3]
def byQuarter (f : Fin 4 → Nat) : Four := ⟨f 0,f 1,f 2,f 3⟩
def zeroPayments : Four := ⟨0,0,0,0⟩
def statutoryDay (ca : Bool) (kind : Entity) (k : Fin 4) : Date :=
  ⟨2025,Advance.part (Advance.dueMonths (if ca then .ordinary else kind)) k,15⟩
-- June 15 is a Sunday. Grace for its installment does not backdate
-- amounts the same remittance pays against older arrears.
def timelyThrough (ca : Bool) (kind : Entity) (k : Fin 4) :=
  if k = 1 then Date.mk 2025 6 16 else statutoryDay ca kind k
def interestEnds (ca : Bool) (kind : Entity) : Date :=
  ⟨2026,Advance.closingMonth ca kind,15⟩
theorem calendar_grace_matches_next_day (ca : Bool) (k : Entity) :
    Returns.following (statutoryDay ca k 1) [] = some (timelyThrough ca k 1) := by
  cases ca <;> cases k <;> decide +kernel

structure EstimatePayment where
  sourceID : Nat
  credited : Date
  cents : Nat
  deriving Repr, ToJson, FromJson, DecidableEq
-- Inputs are legally effective payment dates, including the proper
-- credit date for an overpayment carried forward from a prior year.
def validPayments (ps : List EstimatePayment) :=
  (ps.map (·.sourceID)).eraseDups.length == ps.length &&
    ps.all (fun p => p.credited.valid && 2025 ≤ p.credited.year)
def chronological (ps : List EstimatePayment) :=
  let earlier := fun (a b : EstimatePayment) => decide (a.credited.stamp ≤ b.credited.stamp)
  if (ps.zipWith earlier ps.tail).all id then ps else ps.mergeSort earlier
def paymentsBy (deadline : Date) (ps : List EstimatePayment) :=
  ((ps.filter (fun p => p.credited.stamp ≤ deadline.stamp)).map (·.cents)).sum

def subtractFour (a b : Four) : Four :=
  ⟨a.first-b.first,a.second-b.second,a.third-b.third,a.last-b.last⟩
def olderFirst (owed : Four) (cents : Nat) : Four :=
  let one := Advance.route false owed.first owed.second cents
  let two := Advance.route false owed.third owed.last one.surplus
  ⟨one.olderUnpaid,one.thisUnpaid,two.olderUnpaid,two.thisUnpaid⟩
def installmentFirst (k : Option (Fin 4)) (owed : Four) (cents : Nat) : Four :=
  match k.map Fin.val with
  | some 0 => {owed with first := owed.first-cents}
  | some 1 => {owed with second := owed.second-cents}
  | some 2 => {owed with third := owed.third-cents}
  | some 3 => {owed with last := owed.last-cents}
  | _ => owed
def afterPayment (priority : Option (Fin 4)) (owed : Four) (cents : Nat) : Four :=
  let outstanding := installmentFirst priority owed cents
  olderFirst outstanding (cents-(owed.sum-outstanding.sum))
theorem older_first_balance (owed : Four) (paid : Nat) :
    (olderFirst owed paid).sum = owed.sum-paid := by
  simp only [olderFirst,Advance.route,Bool.false_eq_true,↓reduceIte,Four.sum]; omega
theorem no_double_payment (priority : Option (Fin 4)) (owed : Four) (paid : Nat) :
    (afterPayment priority owed paid).sum + paid = owed.sum + (paid-owed.sum) := by
  have bound : (installmentFirst priority owed paid).sum ≤ owed.sum ∧
      owed.sum ≤ (installmentFirst priority owed paid).sum+paid := by
    unfold installmentFirst
    split <;> simp only [Four.sum] <;> omega
  simp only [afterPayment,older_first_balance]
  omega

def caPriority (ca : Bool) (k : Entity) (d : Date) :=
  if ca then quarterNumbers.find? (fun i => d == statutoryDay ca k i || d == timelyThrough ca k i)
  else none
structure AppliedPayment where
  receipt : EstimatePayment
  distribution : Four
  excess : Nat
  deriving Repr, ToJson, DecidableEq
def allocatePayments (ca : Bool) (k : Entity) (due : Four) : List EstimatePayment → List AppliedPayment
  | [] => []
  | p::ps =>
    let next := afterPayment (caPriority ca k p.credited) due p.cents
    ⟨p,subtractFour due next,p.cents-due.sum⟩ :: allocatePayments ca k next ps

structure PrincipalCost where
  principalCents : Nat
  throughDay : Date
  days : Nat
  numeratorOver36500 : Nat
  deriving Repr, ToJson, DecidableEq
def costOfBalance (ca : Bool) (due stop : Date) (cents : Nat) : PrincipalCost :=
  ⟨cents,stop,civilDay stop-civilDay due,Advance.penaltyNumerator ca ⟨cents,due,none,stop⟩⟩

-- Each principal slice has one end date. Receipts after the statutory
-- cutoff still credit the return, but cannot extend the penalty period.
def unpaidSlices (ca : Bool) (k : Fin 4) (due stop : Date) (cents : Nat) :
    List AppliedPayment → List PrincipalCost
  | [] => if cents = 0 then [] else [costOfBalance ca due stop cents]
  | x::xs =>
    let amount := min cents (Advance.part x.distribution k)
    let paid := x.receipt.credited
    let last := if stop.stamp < paid.stamp then stop else paid
    let rest := unpaidSlices ca k due stop (cents-amount) xs
    if amount = 0 then rest else costOfBalance ca due last amount :: rest
theorem every_cent_timed_once (ca : Bool) (k : Fin 4) (due stop : Date) (payments : List AppliedPayment)
    (cents : Nat) :
    ((unpaidSlices ca k due stop cents payments).map PrincipalCost.principalCents).sum = cents := by
  induction payments generalizing cents with
  | nil => simp only [unpaidSlices]; split <;> simp [*,costOfBalance]
  | cons x xs ih =>
    simp only [unpaidSlices]
    split <;> simp only [List.map_cons,List.sum_cons,costOfBalance,ih] <;> omega

structure InstallmentCost where
  statutory : Date
  timely : Date
  requiredCents : Nat
  appliedTimelyCents : Nat
  shortfallCents : Nat
  exceptedCents : Nat
  unpaidAfterReceiptsCents : Nat
  charged : List PrincipalCost
  deriving Repr, ToJson, DecidableEq
def installmentCost (ca : Bool) (kind : Entity) (i : Fin 4) (principal relief : Nat)
    (allocations : List AppliedPayment) : InstallmentCost :=
  let due := statutoryDay ca kind i
  let timely := timelyThrough ca kind i
  let late := fun (p : AppliedPayment) => decide (p.receipt.credited.stamp > timely.stamp)
  let amount := fun (xs : List AppliedPayment) => (xs.map (fun p => Advance.part p.distribution i)).sum
  let paid := amount (allocations.filter (fun p => !late p))
  let short := principal-paid
  let excused := min short relief
  ⟨due,timely,principal,paid,short,excused,principal-amount allocations,
    unpaidSlices ca i due (interestEnds ca kind) (short-excused) (allocations.filter late)⟩
structure PaymentAccount where
  totalCreditsCents : Nat
  allocation : List AppliedPayment
  installments : List InstallmentCost
  underpaymentNumeratorOver36500 : Nat
  estimatedPenaltyCents : Nat
  deriving Repr, ToJson, DecidableEq
def calendarAccount (ca : Bool) (kind : Entity) (due relief : Four) (ps : List EstimatePayment) :
    Option PaymentAccount := do
  guard (validPayments ps)
  let applied := allocatePayments ca kind due (chronological ps)
  let bills := quarterNumbers.map (fun i =>
    installmentCost ca kind i (Advance.part due i) (Advance.part relief i) applied)
  let n := ((bills.flatMap (·.charged)).map (·.numeratorOver36500)).sum
  return ⟨(ps.map (·.cents)).sum,applied,bills,n,(n+18250)/36500⟩

def mayAndJune (ca : Bool) :=
  let owed : Four := ⟨200000,100000,0,0⟩
  let deposits := [⟨1,⟨2025,5,15⟩,100000⟩,⟨2,⟨2025,6,16⟩,100000⟩,⟨3,⟨2025,7,2⟩,100000⟩]
  calendarAccount ca .ordinary owed zeroPayments deposits
set_option maxRecDepth 100000 in
theorem partial_weekend_payment :
    (mayAndJune true).map (fun c => c.installments.map (·.shortfallCents)) = some [200000,0,0,0] ∧
    (mayAndJune false).map (fun c => c.installments.map (·.shortfallCents)) = some [200000,100000,0,0] ∧
    (mayAndJune true).map (·.underpaymentNumeratorOver36500) = some 86200000 ∧
    (mayAndJune false).map (·.underpaymentNumeratorOver36500) = some 76300000 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
