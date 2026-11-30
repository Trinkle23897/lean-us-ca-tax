import TaxLaw.DiscountArticles

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open Markets (ShortBond)

inductive BillHolder where
  | investor | accrual | inventory | bank | fund | hedge | stripperOrSuccessor
  deriving DecidableEq, Repr, ToJson, FromJson

structure PassThroughPeriod where
  avoidedAccrual : Bool
  atLeast20PercentDaysInAcquisitionYear : Nat
  previouslyRequired : Bool
  consentToEnd : Bool
  deriving Repr, ToJson, FromJson

def requiresBillAccrual (p : PassThroughPeriod) :=
  p.avoidedAccrual || Markets.passThroughAccrual p.atLeast20PercentDaysInAcquisitionYear
    p.previouslyRequired p.consentToEnd

structure BillDetails where
  bill : ShortBond
  reason : BillHolder := .investor
  passThrough : Option PassThroughPeriod := none
  dailyYield : Option (Nat × Nat) := none
  currentBasis : Nat
  interest : Markets.InterestLimit
  holderPaymentAndElectionVerified : Bool
  deriving Repr, ToJson, FromJson

def holdingBill (x : BillDetails) : ShortBond :=
  {x.bill with
    mandatoryHolder1281b1 := x.bill.mandatoryHolder1281b1 || x.reason != .investor,
    avoidanceOrAcquiredInRequiredAccrualPeriod :=
      x.bill.avoidanceOrAcquiredInRequiredAccrualPeriod || x.passThrough.any requiresBillAccrual}

def compoundedBill (initial n d days : Nat) :=
  Markets.scaled initial ((d+n)^days-d^days) (d^days)

/-- Cumulative since purchase. For a nongovernment OID obligation
    the yield derives from issuance even for a later holder. A
    daily-yield election here uses a zero-coupon maturity and verifies
    the resulting redemption amount. -/
def billThrough (x : BillDetails) (use1283 : Bool) (through : California.Date) : Option Nat := do
  let b := x.bill
  if through.stamp ≤ b.bought.stamp then return 0
  match x.dailyYield with
  | none => return Markets.portionShort {b with examined := through} use1283
  | some (n,d) =>
    guard (d>0 && b.otherAccruedThisYear==0)
    let bought := b.government || (use1283 && b.acquisitionMethod1283)
    let first := if bought then b.bought else b.issued
    let amount := if bought then b.purchasePrice else b.issuePrice
    let compound := fun day => compoundedBill amount n d (civilDay day-civilDay first)
    guard (compound b.maturity == b.redemption-amount)
    return compound through-compound b.bought

structure BillPosting where
  mandatory : Bool
  acquisitionOrOID : Nat
  thisYearDiscount : Nat
  unpaidCoupon : Nat
  newIncome : Nat
  basisAfter : Nat
  outlay : Option Markets.InterestResult
  deriving DecidableEq, Repr, ToJson

def billForYear (x : BillDetails) : Option BillPosting := do
  let b := holdingBill x
  guard (x.holderPaymentAndElectionVerified && Markets.shortTerm b && b.examined.valid2025 &&
    x.passThrough.all (fun p => p.atLeast20PercentDaysInAcquisitionYear ≤ 366))
  let now ← billThrough x true b.examined
  let previous ← billThrough x true ⟨2024,12,31⟩
  let active := Markets.accruesShort b
  let discount := now-max previous b.discountAlreadyIncludible
  let coupon := b.otherAccruedThisYear-b.couponAlreadyIncludible
  let income := if active then discount+coupon else 0
  let cost := {x.interest with accrualSubjectToDeferral := now-previous+coupon}
  return ⟨active,now,discount,coupon,income,x.currentBasis+income,
    if active then none else some (Markets.interestTiming cost)⟩

def emptyBillPosting : BillPosting := ⟨false,0,0,0,0,0,none⟩

def shortIncomeRows (x : BillDetails) : TradeRows :=
  let r := billForYear x
  let n := r.getD emptyBillPosting
  let active := n.mandatory
  let reason := fun k => active && x.reason == k
  let p := x.passThrough.getD ⟨false,0,false,false⟩
  let group := x.passThrough.isSome
  let threshold := p.atLeast20PercentDaysInAcquisitionYear
  let held := group && requiresBillAccrual p
  [[valueIf active n.newIncome,checkIf r.isNone "Verify short maturity, holder, periods and discount already included"],
   [valueIf active n.thisYearDiscount],[valueIf active n.unpaidCoupon],[traceIf active "Current inclusion"],
   [traceIf (reason .accrual) "Accrual taxpayer"],[traceIf (reason .inventory) "Customer inventory"],
   [traceIf (reason .bank) "Bank"],[traceIf (reason .fund) "RIC or common trust fund"],
   [traceIf (reason .hedge) "Identified hedge"],[traceIf (reason .stripperOrSuccessor) "Stripper or basis successor"],
   [traceIf held "Required pass-through"],[traceIf p.avoidedAccrual "Accrual avoidance"],
   [dateIf (held && !p.avoidedAccrual) x.bill.bought],[traceIf held "Required period at acquisition"],
   [traceIf (group && !p.previouslyRequired && threshold≥90) "Begin required period"],
   [traceIf (group && p.previouslyRequired && threshold<90 && p.consentToEnd) "Consented termination"],
   [countIf group threshold,ratioIf group 20 100],[traceIf group "Pass-through entity"],
   [traceIf (!x.bill.government && !x.bill.acquisitionMethod1283) "Use original issue discount"]]

def shortExpenseRows (x : BillDetails) : TradeRows :=
  let r := billForYear x
  let v := r.getD emptyBillPosting
  let deferred := v.outlay.isSome
  let interest := v.outlay.getD ⟨0,0,0,0⟩
  let b := x.bill
  [[valueIf deferred interest.deferredNow,checkIf r.isNone "Verify §1281 scope and current-year portions"],
   [valueIf deferred v.thisYearDiscount],[valueIf deferred v.unpaidCoupon],
   [traceIf v.mandatory "Current inclusion displaces deferral"],
   [traceIf b.election1282 "Election for acquisitions beginning with first effective year"],
   [traceIf b.election1282 "Continues until consent to revoke"],
   [valueIf deferred interest.availableNow,valueIf deferred interest.remainder],
   [traceIf (!b.government && !b.acquisitionMethod1283) "Nongovernment original discount"]]

def shortBasisRows (x : BillDetails) : TradeRows :=
  let r := billForYear x
  let ok := r.isSome
  let v := r.getD emptyBillPosting
  let b := x.bill
  let purchase := b.government || b.acquisitionMethod1283
  let spread := b.redemption-(if purchase then b.purchasePrice else b.issuePrice)
  let days := civilDay b.maturity-civilDay (if purchase then b.bought else b.issued)
  let elected := ok && x.dailyYield.isSome
  let fixed := ok && !elected
  let (rate,period) := x.dailyYield.getD (0,1)
  [[valueIf ok v.acquisitionOrOID,checkIf (!ok && !b.exempt) "Verify dates, price, elections and prior inclusions"],
   [dateIf ok b.maturity],[traceIf b.exempt "Tax-exempt short debt excluded"],
   [valueIf ok (b.redemption-b.purchasePrice)],[valueIf ok b.redemption],[valueIf ok b.purchasePrice],
   [valueIf ok v.thisYearDiscount],[ratioIf fixed spread days],[valueIf fixed spread],[countIf fixed days],
   [valueIf elected v.acquisitionOrOID],[ratioIf elected rate period],
   [countIf elected (civilDay b.examined-civilDay b.bought)],[traceIf elected "Irrevocable yield election"],
   [traceIf (ok && !b.government) "Special nongovernment rule"],[valueIf (ok && !purchase) spread],
   [countIf (ok && !purchase) days],[dateIf b.acquisitionMethod1283 b.bought],
   [traceIf b.acquisitionMethod1283 "Acquisition method for all later purchases until consent to revoke"],
   [valueIf ok v.basisAfter],[valueIf ok v.newIncome],
   [traceIf v.mandatory "Exclude duplicate §454(b) or §1271(a)(3)–(4) income"]]

def yearCrossingBill (mandatory : Bool) : BillDetails :=
  let bill : ShortBond :=
    ⟨⟨2024,10,2⟩,⟨2024,10,2⟩,⟨2025,3,31⟩,⟨2025,3,31⟩,false,true,102700,100000,100000,
     false,mandatory,false,false,0,0,if mandatory then 1350 else 0⟩
  {bill,currentBasis := if mandatory then 101350 else 100000,
   interest := ⟨4000,0,0,0,false,.sold⟩,holderPaymentAndElectionVerified := true}

theorem january_starts_new_bill_accrual :
    (billForYear (yearCrossingBill true)).map (fun p => (p.newIncome,p.basisAfter)) = some (1350,102700) ∧
    (billForYear (yearCrossingBill false)).bind (·.outlay) = some ⟨4000,1350,1350,0⟩ ∧
    !requiresBillAccrual ⟨false,89,false,false⟩ ∧ requiresBillAccrual ⟨false,90,false,false⟩ :=
  by decide +kernel

end TaxLaw.BusinessCreditsLaw
