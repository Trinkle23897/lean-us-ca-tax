import TaxLaw.FilmCredit

namespace TaxLaw.Incentives
open Lean

inductive Route where
  | income | sales | periodic (governing : Option RefundEdition)
  deriving Repr, ToJson, FromJson

structure Show where
  production : Production
  route : Route
  netTaxAfterOther : Nat
  incomeCreditsAlreadyUsedByGroup : Nat
  previousSalesByGroup : Nat
  refundableStateSales : Nat
  laterStateSalesThisYear : Nat
  otherDue : Nat
  soleTimelyElected2025WithEntireOneCertificate : Bool
  deriving Repr, ToJson, FromJson

structure Filed where
  issued : Nat
  incomeUsed : Nat := 0
  incomeCarryRegular : Nat := 0
  salesUsed : Nat := 0
  salesCash : Nat := 0
  salesUnclaimed : Nat := 0
  periodic : Option Stream := none
  offsetsOtherDueCents : Nat := 0
  periodicRefundCents : Nat := 0
  blockedAnnualCentsFor2027 : Nat := 0
  deriving Repr, DecidableEq, ToJson

def filing (q : Show) : Except String Filed := do
  let n := q.production.certified
  if !productionTest .fourth q.production || !q.soleTimelyElected2025WithEntireOneCertificate ||
      creditPreview .fourth q.production < n || q.previousSalesByGroup > 5000000 ||
      q.incomeCreditsAlreadyUsedByGroup > 5000000 then
    throw "Confirm program 4.0, legal version, CFC certificate, other credits, 2025 return, election, and eligible sales in each statutory period"
  let allowed := min q.netTaxAfterOther n
  let pool := 5000000-q.incomeCreditsAlreadyUsedByGroup
  match q.route with
  | .income =>
    let used := min allowed pool
    return {issued := n, incomeUsed := used, incomeCarryRegular := n-used}
  | .sales =>
    let (a,b,c) := filmSales2025 ⟨true,n,q.previousSalesByGroup,q.refundableStateSales,q.laterStateSalesThisYear⟩
    return {issued := n, salesUsed := b, salesCash := a, salesUnclaimed := c}
  | .periodic ed =>
    if ed != some .form2025 then throw "Establish the original 2025 election and governing schedule before estimating a 2025 refund. The 2026 text differs"
    if allowed > pool || allowed == n then
      throw "Confirm tax vs credit excesses. This illustration requires the full net-tax portion to fit under the cap"
    let plan := payments .form2025 (n-allowed)
    let available := min ((pool-allowed)*100) plan.annualCents
    let offset := min available (q.otherDue*100)
    return { issued := n, incomeUsed := allowed, periodic := some plan,
             offsetsOtherDueCents := offset, periodicRefundCents := available-offset,
             blockedAnnualCentsFor2027 := plan.annualCents-available }

def documentary (kind : Route) (otherUsed := 4850000) : Show :=
  let p : Production := ⟨.feature,1200000,0,0,0,0,7500,6500,true,420000,true⟩
  ⟨p,kind,100000,otherUsed,4800000,55000,250000,3000,true⟩
def refundShow (otherUsed := 4850000) := documentary (.periodic (some .form2025)) otherUsed

theorem first_certificate :
    (filing (refundShow 4850000)).toOption.map Filed.blockedAnnualCentsFor2027 = some 760000 ∧
    (filing (documentary (.periodic none))).toOption.isNone ∧
    (filing (documentary (.periodic (some .statutes2026)))).toOption.isNone ∧
    (filing (documentary .sales)).toOption.map Filed.salesUnclaimed = some 220000 := by
  decide +kernel

end TaxLaw.Incentives
