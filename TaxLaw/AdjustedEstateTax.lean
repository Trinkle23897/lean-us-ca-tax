import TaxLaw.PriorTransfers

namespace TaxLaw.IncomeDeductionsLaw
open Lean
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

/-- Tax before other credits comes from the same date and valuations on
Form 706. Schedule P countries are disjoint. For this joint computation
the property received by prior transfer is U.S.-situs, fully included
at its net value and has no overlapping deductions or prior gift credit. -/
structure SchedulePQ where
  estate : TransferBase
  foreign : DeathAbroad
  prior : PriorTransfers
  domesticPriorPropertyDistinctAndNoOtherCredits : Bool
  deriving Repr, ToJson, FromJson

structure SchedulePQResult where
  bill : UnifiedBill
  byCountry : List (String × Nat)
  schedulePCents : Nat
  withoutTransferCents : Nat
  scheduleQCents : Nat
  federalEstateCents : Nat
  caEstateCents : Nat
  totalCents : Nat
  deriving Repr, ToJson, DecidableEq

def foreignFor (p : SchedulePQ) (tax gross : Nat) :=
  {p.foreign with taxAfter2010And2012Cents := tax, netEstateAfter2055And2056 := gross}

def schedulePQ (x : SchedulePQ) : Option SchedulePQResult := do
  let y := x.estate
  guard (x.domesticPriorPropertyDistinctAndNoOtherCredits && y.allowableDeductions.isEmpty &&
    y.gifts.isEmpty && x.prior.death == y.death && x.prior.charity == 0 && checkedTransfers x.prior)
  let bill ← transferBill y
  let overseas := foreignFor x bill.afterUnifiedCents y.grossForTax
  let remove := eligibleTransferred x.prior
  guard (checkCountries overseas && remove ≤ y.grossForTax &&
    y.returnForPortability.completeFiled == some overseas.window.estateReturnFiled)
  let p := creditCountries overseas
  let reduced := y.grossForTax-remove
  let cost := Succession.taxAt (Succession.eligibleDeath true y.optedOut y.service) reduced -
    estateCap bill.basic (history2001 y)
  let alt := foreignFor x cost reduced
  guard ((alt.countries.map DeathCountry.federalNetIncluded).sum ≤ reduced)
  let without := cost-creditCountries alt
  let prior := {x.prior with
    afterOtherCreditsCents := bill.afterUnifiedCents-p
    taxWithoutAllQualifyingTransfersCents := without
    grossAfterExpensesAndLosses := y.grossForTax}
  let q := priorTotal prior
  let federal := bill.afterUnifiedCents-p-q
  let details := overseas.countries.map (fun t =>
    (t.name,if nationalityBar overseas then 0 else separateCredit overseas t))
  return ⟨bill,details,p,without,q,federal,bill.caDeathCents,federal+bill.caDeathCents⟩

def pqRule (k : String) (x : SchedulePQ) : Option (Resolution SchedulePQResult) := do
  guard (k == "US:2013" || k == "US:2014")
  let r ← schedulePQ x
  return .onlyWhen true r r

theorem pq_cases (k : String) (p : SchedulePQ) (v : SchedulePQResult) :
    resolve (pqRule k) p = some v ↔ permits (pqRule k) p v :=
  prescribed_effect _ _ _
def doubleTransfer (recent : Bool) : SchedulePQ :=
  let q := priorExample recent
  let x := domesticTransfer 2025 14990000
  let e := {x.returnForPortability with
    completeFiled := some twoCountries.window.estateReturnFiled
    actualEstateDue := Succession.dueEstate q.death}
  ⟨{x with death := q.death,returnForPortability := e},twoCountries,q,true⟩

set_option maxRecDepth 30000 in
theorem aggregate_schedule_results :
    (schedulePQ (doubleTransfer true)).map SchedulePQResult.totalCents = some 6200000 ∧
    (schedulePQ (doubleTransfer false)).map SchedulePQResult.totalCents = some 9300000 := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
