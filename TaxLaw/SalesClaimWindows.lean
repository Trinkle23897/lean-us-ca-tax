import TaxLaw.RefundClockCalendar
import TaxLaw.SalesRefund
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.ReturnsAndCollectionLaw
open Lean
open Procedure
structure SalesTiming where
  claim : SalesClaim
  life : History
  deriving Repr, ToJson, FromJson

def periodsLive (r : LimitInput) (h : History) (d : Date) :=
  let cycle := monthEndAfter (r.annualPeriodEnding.getD (quarterEnd r.dayInQuarter)) 1
  fitsPeriod .californiaSales h 36 cycle d || fitsPeriod .californiaSales h 6 r.paid d ||
    r.coveredDeterminationFinal.any fun whenFinal => fitsPeriod .californiaSales h 6 whenFinal d

def properDates (x : LimitInput) :=
  x.dayInQuarter.valid && x.paid.valid && x.approvalDay.valid && x.paid.stamp≤x.approvalDay.stamp &&
  ![x.annualPeriodEnding,x.coveredDeterminationFinal,x.waiver6488EndsExclusive].any
    (fun d => d.any fun y => !y.valid) &&
  !x.properClaimFiled.any (fun d => !d.valid || d.stamp<x.paid.stamp || x.approvalDay.stamp<d.stamp) &&
  !x.coveredDeterminationFinal.any (fun d => x.approvalDay.stamp<d.stamp)

structure SalesWindows where
  unsuspended6902End : Date
  mayApproveWithin6902 : Bool
  mandatory6902point3 : Bool
  allocationIfApproved : Option (Nat × Nat)
  deriving Repr, ToJson, DecidableEq

/-- No other special periods or calendar adjustment. A waiver supplies
    its actual exclusive end. Suspension is evaluated separately on
    each statutory §6902(a) clock. It never adds days to §6902.3. -/
def timingOrder (k : String) (q : SalesTiming) : Option (Resolution SalesWindows) := do
  let r := q.claim.dates
  guard (["6902","6902.3","6902.4"].contains k && q.life.usable && properDates r)
  let v := reply q.claim
  let forced := v.mustApproveUnder6902point3
  let pausedClock := periodsLive r q.life r.approvalDay ||
    r.properClaimFiled.any (periodsLive r q.life)
  let ok := v.fitsOrdinaryOrWaiver || pausedClock
  let excess := q.claim.excessCertifiedCents
  let offset := min excess q.claim.amountsDueCents
  let award := some (offset,excess-q.claim.amountsDueCents)
  return ⟨forced || ok,forced,⟨v.ordinaryEnd,false,false,none⟩,
    ⟨v.ordinaryEnd,true,false,award⟩,⟨v.ordinaryEnd,ok,true,award⟩⟩

theorem credit_only_once (k : String) (q : SalesTiming) (v : SalesWindows) (c b : Nat)
    (h : resolve (timingOrder k) q=some v) (got : v.allocationIfApproved=some (c,b)) :
    c+b=q.claim.excessCertifiedCents ∧ (b>0 → c=q.claim.amountsDueCents) := by
  by_cases good : (["6902","6902.3","6902.4"].contains k && q.life.usable && properDates q.claim.dates)=true
  · simp only [resolve,timingOrder,guard,good] at h
    simp [Resolution.result] at h
    split at h <;> grind
  · simp only [resolve,timingOrder,guard,good] at h
    simp [failure] at h

def overdueSales (lateDays : Nat) (disabled : Bool) : SalesTiming :=
  let h := if disabled then overlapHistory (civilDay ⟨2026,10,1⟩) 12 else activeHistory
  let q : LimitInput :=
    ⟨none,⟨2025,12,15⟩,⟨2026,1,15⟩,none,none,some ⟨2029,2,lateDays⟩,⟨2029,8,13⟩,false⟩
  ⟨⟨q,false,600000,200000⟩,h⟩

def forcedSales : SalesTiming := ⟨compelled true,activeHistory⟩

theorem enforcement_has_own_authority :
    resolve (timingOrder "6902.3") forcedSales =
       some ⟨⟨2024,2,29⟩,false,true,some (1300000,6700000)⟩ := by decide +kernel

theorem five_days_preserve_later_approval :
    resolve (timingOrder "6902") (overdueSales 5 false)=some ⟨⟨2029,1,31⟩,false,false,none⟩ ∧
    resolve (timingOrder "6902.4") (overdueSales 5 true)=
       some ⟨⟨2029,1,31⟩,true,false,some (200000,400000)⟩ ∧
    resolve (timingOrder "6902.4") (overdueSales 6 true)=some ⟨⟨2029,1,31⟩,false,false,none⟩ :=
  by decide +kernel

theorem sales_time_and_credit (k : String) (x : SalesTiming) (v : SalesWindows) :
    resolve (timingOrder k) x=some v ↔ permits (timingOrder k) x v :=
  prescribed_effect (timingOrder k) x v
end TaxLaw.ReturnsAndCollectionLaw
