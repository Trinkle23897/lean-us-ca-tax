import TaxLaw.MarketEntries
import TaxLaw.LateActions
import TaxLaw.ReleaseClocks

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

structure DatedCredit where
  day : California.Date
  cents : Nat
  deriving Repr, ToJson, FromJson
structure DemandTax where
  notice : California.Date
  totalDueCents : Nat
  additionalTaxCents : Nat
  payments : List DatedCredit := []
  excused : Bool := false
  deriving Repr, ToJson, FromJson
structure DelinquentFile where
  originalPayDue : California.Date
  extendedPayDue : California.Date
  extendedFileDue : California.Date
  asOf : California.Date
  requiredCents : Nat
  shownCents : Nat
  creditsCents : Nat := 0
  filed : Option California.Date := none
  payments : List DatedCredit := []
  demands : List DemandTax := []
  chapter1 : Bool := true
  estimatedTaxOnly : Bool := false
  substituteReturn : Bool := false
  partnershipTrackingFailure : Bool := false
  fraudulent : Bool := false
  filingExcused : Bool := false
  shownPaymentExcused : Bool := false
  excusedPaymentMonthStarts : List California.Date := []
  individual : Bool := true
  installments : List (California.Date × California.Date) := []
  intentToLevy : Option California.Date := none
  immediateDemand : Option California.Date := none
  holidays : List California.Date := []
  deriving Repr, ToJson, FromJson
def DelinquentFile.timelyIndividual (x : DelinquentFile) :=
  x.individual && x.filed.any (fun d => d.stamp ≤ x.extendedFileDue.stamp)
def receiptsAt (ps : List DatedCredit) (d : California.Date) :=
  ((ps.filter (fun p => p.day.stamp ≤ d.stamp)).map (·.cents)).sum
def grace6651 (q : DemandTax) (holidays : List California.Date) :=
  if q.totalDueCents ≥ 10000000 then TraderRights.businessAfter q.notice 10 holidays
  else Returns.following (California.Statute.plusDays 21 q.notice) holidays
/-- A month-end due date always advances to month end. Otherwise the
    original day number controls each period, including after February. -/
def penaltyBoundary (d : California.Date) (n : Nat) :=
  if (California.Statute.plusDays 1 d).day == 1 then Procedure.monthEndAfter d n else Procedure.months d n
def penaltyMonths (d stop : California.Date) :=
  let n := Additions.partMonths d stop
  if n > 0 && stop.stamp ≤ (penaltyBoundary d (n-1)).stamp then n-1 else n
def overdueBps (x : DelinquentFile) (lo hi : California.Date) : Nat :=
  let agreement := x.timelyIndividual && x.installments.any (fun (a,b) =>
    a.stamp ≤ hi.stamp && a.stamp ≤ x.asOf.stamp && b.stamp ≥ lo.stamp)
  let raised := x.intentToLevy.any (fun d => (California.Statute.plusDays 10 d).stamp < lo.stamp) ||
    x.immediateDemand.any (fun d => d.stamp < lo.stamp)
  if x.excusedPaymentMonthStarts.contains lo then 0 else if agreement then 25 else if raised then 100 else 50
structure PaymentMonths where
  bps : Nat := 0
  chargeUnits : Nat := 0
  concurrentUnits : Nat := 0
  deriving Repr, DecidableEq, ToJson
def lateLedger (x : DelinquentFile) (due : California.Date) (base : Nat)
    (credits : List DatedCredit) (filingMonths : Nat) : PaymentMonths :=
  let endOverlap := penaltyBoundary x.extendedFileDue filingMonths
  let n := min (100+x.excusedPaymentMonthStarts.length) (penaltyMonths due x.asOf)
  (List.range n).foldl (fun acc i =>
    let prev := penaltyBoundary due i
    let lo := California.Statute.plusDays 1 prev
    let hi := penaltyBoundary due (i+1)
    let unpaid := base-receiptsAt credits prev
    let r := if unpaid == 0 then 0 else min (2500-acc.bps) (overdueBps x lo hi)
    let fee := r*unpaid
    let overlap := lo.stamp > x.extendedFileDue.stamp && lo.stamp ≤ endOverlap.stamp
    { bps := acc.bps+r, chargeUnits := acc.chargeUnits+fee,
      concurrentUnits := acc.concurrentUnits + if overlap then fee else 0 }) {}
def feeCents (units : Nat) := (units+5000)/10000
structure DelinquencyCharges where
  filingMonths : Nat := 0
  filingBaseCents : Nat := 0
  minimumCents : Nat := 0
  concurrentCents : Nat := 0
  filingCents : Nat := 0
  shownCents : Nat := 0
  demandCents : Nat := 0
  totalCents : Nat := 0
  deriving Repr, DecidableEq, ToJson
def chargeDelinquency (x : DelinquentFile) : Option DelinquencyCharges := do
  let dates := [x.originalPayDue,x.extendedPayDue,x.extendedFileDue,x.asOf] ++ x.filed.toList ++
    x.intentToLevy.toList ++ x.immediateDemand.toList ++ x.holidays ++ x.excusedPaymentMonthStarts
  guard (dates.all California.Date.valid && [2025,2026].contains x.extendedFileDue.year &&
    x.originalPayDue.stamp ≤ x.extendedPayDue.stamp && x.filed.all (fun d => d.stamp ≤ x.asOf.stamp) &&
    x.payments.all (fun p => p.day.valid && p.day.stamp ≤ x.asOf.stamp) &&
    x.installments.all (fun (a,b) => a.valid && b.valid && a.stamp ≤ b.stamp))
  if x.estimatedTaxOnly then return {}
  let stop := x.filed.getD x.asOf
  let months := if x.filingExcused || x.partnershipTrackingFailure then 0 else
    min 5 (penaltyMonths x.extendedFileDue stop)
  let unpaid := x.requiredCents-x.creditsCents-receiptsAt x.payments x.originalPayDue
  let shown := min x.shownCents x.requiredCents - x.creditsCents
  let accrued : PaymentMonths :=
    if x.shownPaymentExcused || !(x.filed.isSome || x.substituteReturn || x.partnershipTrackingFailure) then {}
    else lateLedger x x.extendedPayDue shown x.payments months
  let filingUnits := months*(if x.fraudulent then 1500 else 500)*unpaid
  let floor := if months > 0 && x.chapter1 && civilDay stop > civilDay x.extendedFileDue+60 then
    min unpaid (if x.extendedFileDue.year == 2025 then 51000 else 52500) else 0
  let filing := max floor (feeCents (filingUnits-accrued.concurrentUnits))
  let paidFee := feeCents accrued.chargeUnits
  let mut additional := 0
  for q in x.demands do
    guard (q.notice.valid && q.notice.stamp ≤ x.asOf.stamp && q.additionalTaxCents ≤ q.totalDueCents &&
      q.payments.all (fun p => p.day.valid && p.day.stamp ≤ x.asOf.stamp))
    let due ← grace6651 q x.holidays
    if !q.excused then
      additional := additional + feeCents (lateLedger x due q.additionalTaxCents q.payments 0).chargeUnits
  return ⟨months,unpaid,floor,feeCents accrued.concurrentUnits,filing,paidFee,additional,filing+paidFee+additional⟩

def partialBalance : DelinquentFile :=
  { originalPayDue := ⟨2026,4,15⟩, extendedPayDue := ⟨2026,4,15⟩, extendedFileDue := ⟨2026,4,15⟩,
    asOf := ⟨2026,7,13⟩, filed := some ⟨2026,7,13⟩, requiredCents := 500000, shownCents := 500000,
    payments := [⟨⟨2026,6,1⟩,200000⟩,⟨⟨2026,7,13⟩,300000⟩] }
theorem late_additions_coordinate_after_partial_payment :
    (chargeDelinquency partialBalance).map (fun t => (t.shownCents,t.filingCents,t.totalCents)) =
      some (6500,68500,75000) := by decide +kernel
theorem month_end_keeps_calendar_alignment :
    penaltyMonths ⟨2025,2,28⟩ ⟨2025,3,31⟩ = 1 ∧
    penaltyMonths ⟨2025,2,28⟩ ⟨2025,4,1⟩ = 2 := by decide +kernel

def returnAdditionsRows (x : DelinquentFile) : TradeRows :=
  let w := chargeDelinquency x
  let v := w.getD {}
  let dollars (n : Nat) := ratioIf w.isSome n 100
  let ok (b : Bool) := traceIf b "Included as shown tax"

  List.flatten
    [[[dollars (v.totalCents)],
      [dollars v.filingCents],
      [dollars v.shownCents],
      [dollars v.demandCents],
      [dollars v.minimumCents],
      [dollars v.filingBaseCents],
      [dollars v.filingBaseCents],
      [dollars v.shownCents],
      [dollars v.demandCents],
      [dollars v.concurrentCents],
      [traceIf (x.requiredCents < x.shownCents) "Use smaller liability"],
      [traceIf (x.intentToLevy.isSome || x.immediateDemand.isSome) "Increase rate after earlier trigger"],
      [traceIf (x.intentToLevy.isSome || x.immediateDemand.isSome) "Increase rate after earlier trigger"],
      [dateIf x.intentToLevy.isSome (California.Statute.plusDays 10 (x.intentToLevy.getD x.asOf))],
      [dateIf x.immediateDemand.isSome (x.immediateDemand.getD x.asOf)],
      [traceIf x.estimatedTaxOnly "Estimated tax excluded"]],
     List.replicate 3 [ratioIf x.fraudulent v.filingCents 100],
     List.replicate 3 [traceIf x.substituteReturn "Use Secretary return for payment only"],
     [[traceIf (x.timelyIndividual && !x.installments.isEmpty) "Qualifying agreement months at 25 basis points"],
      [ok x.partnershipTrackingFailure],
      [dollars v.minimumCents],
      [dollars v.minimumCents]]]

def delinquentReturnsCalcRule (k : String) (x : DelinquentFile) : Option (Resolution DelinquencyCharges) := do
  guard (["US:6651"].contains k)
  let r ← chargeDelinquency x
  return .onlyWhen true r r

theorem delinquentReturnsCalc_exact (k : String) (x : DelinquentFile) (r : DelinquencyCharges) :
    resolve (delinquentReturnsCalcRule k) x = some r ↔ permits (delinquentReturnsCalcRule k) x r :=
  prescribed_effect _ _ _

inductive DelinquentReturnsQuestion where
  | returnAdditions (facts : DelinquentFile)
  deriving Repr, ToJson, FromJson

def delinquentReturnsPlan : DelinquentReturnsQuestion → Plan TradeEffect
  | .returnAdditions x => ⟨"US:6651",returnAdditionsRows x⟩

abbrev delinquentReturnsRule := readPlan delinquentReturnsPlan
theorem delinquentReturns_cases (k : String) (x : DelinquentReturnsQuestion) (v : Judgments TradeEffect) :
    resolve (delinquentReturnsRule k) x = some v ↔ permits (delinquentReturnsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
