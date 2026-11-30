import TaxLaw.CarrierPrepay
import TaxLaw.Refunds
import TaxLaw.RefundProtection
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.ReturnsAndCollectionLaw
open Lean
open Procedure
deriving instance Repr, FromJson, ToJson for Procedure.Settlement

/-- Whole waived calendar months only. Accrual starts in 2025 or
    2026. The last month can be partial in the credit case. -/
structure SalesInterest where
  overpaidOn : Date
  settlement : Procedure.Settlement
  taxCents : Nat
  previouslyImposedOnThisAmount : Nat
  foundIntentionalOrCareless : Bool
  claimantRequestedDeferral : Bool
  actuallyWaivedMonths : List Date
  deriving Repr, ToJson, FromJson

structure InterestOnReturn where
  firstDay : Date
  lastDay : Date
  mayRequireWaiverForRequestedDelay : Bool
  accruingMonths : List (Date × Nat)
  earnedCents : Nat
  separatelyReturnPriorInterest : Nat
  deriving Repr, ToJson, DecidableEq

-- https://cdtfa.ca.gov/dataportal/dataset.htm?url=InterestRates
-- §6591.5(b),(d),(e). Annual credit rates in bp. Exact twelfths.
def salesRefundRates (firstDay lastDay : Date) : List (Date × Nat) :=
  let n := FilingCredit.monthIndex lastDay+1-FilingCredit.monthIndex firstDay
  (List.range n).map fun offset =>
    let d := months firstDay offset
    (d,if d.stamp < 20250701 then 500 else 400)

def datesUsable (paid : Date) : Procedure.Settlement → Bool
  | .credit d => d.valid
  | .refund day notice => day.valid && day.stamp≥paid.stamp &&
      !notice.any (fun d => !d.valid || d.stamp<paid.stamp)

def interestOnSales (k : String) (q : SalesInterest) : Option (Resolution InterestOnReturn) := do
  guard ((k=="6907" || k=="6908") && q.overpaidOn.valid && datesUsable q.overpaidOn q.settlement)
  let accrual := branch (refundAccrual 1 31) (q.overpaidOn,q.settlement)
  let firstDay := accrual.fromDate
  let lastDay := accrual.toDate
  guard (firstDay.year≥2025 && firstDay.year≤2026 && lastDay.year≤2026)
  let raw := salesRefundRates firstDay lastDay
  guard ((q.actuallyWaivedMonths.isEmpty || q.claimantRequestedDeferral) &&
    q.actuallyWaivedMonths.all (fun d => (raw.map Prod.fst).contains d))
  let effective := raw.filter fun m => !q.actuallyWaivedMonths.contains m.1
  let compute (rates : List (Date × Nat)) :=
    InterestOnReturn.mk firstDay lastDay q.claimantRequestedDeferral rates
      (Insurers.simpleCents q.taxCents false (rates.map Prod.snd)) q.previouslyImposedOnThisAmount
  return ⟨firstDay.stamp≤lastDay.stamp,q.foundIntentionalOrCareless,compute [],compute effective,compute []⟩

def JuneAndJuly (careless waived : Bool) : SalesInterest :=
  ⟨⟨2025,5,15⟩,.refund ⟨2025,8,29⟩ (some ⟨2025,6,25⟩),
    1200000,6500,careless,waived,if waived then [⟨2025,7,1⟩] else []⟩

def inspectInterest (q : SalesInterest) :=
  (resolve (interestOnSales "6907") q).map (fun x => (x.earnedCents,x.separatelyReturnPriorInterest))

theorem notice_caps_accrual :
  inspectInterest (JuneAndJuly false false)=some (9000,6500) ∧
  inspectInterest (JuneAndJuly false true)=some (5000,6500) ∧
  inspectInterest (JuneAndJuly true false)=some (0,6500) ∧
  inspectInterest {JuneAndJuly false false with settlement := .refund ⟨2025,8,29⟩ none}=
    some (17000,6500) := by decide +kernel

theorem authority_for_sales_interest (k : String) (x : SalesInterest) (v : InterestOnReturn) :
    resolve (interestOnSales k) x=some v ↔ permits (interestOnSales k) x v :=
  prescribed_effect (interestOnSales k) x v
end TaxLaw.ReturnsAndCollectionLaw
