import TaxLaw.OwnerElection
namespace TaxLaw.OwnerBill
open Lean
open Quoted
open PassThrough
structure Result where
  entity : Inclusion
  securedBill : California.Property.Bill
  collectedThisYearCents : Nat
  eligiblePropertyDollars : Nat
  escrowNotDeductedCents : Nat
  ownerNetUnderIncomeElection : Int
  final : OptionalSales.Account
  usedPteCredit : Nat
  unabsorbedPte2025 : Nat
  personalAndEntityIncomeTaxes : Int
  deriving Repr,ToJson

def collect (b : Inclusion) (home : CountyCharge.Result) (sale : OptionalSales.Account) : Result :=
  let r := home.paid
  let used := sale.income.taxes.california.creditsUsed.pte.toNat
  ⟨b,r.bill,r.totalToCollectorIn2025Cents,r.propertyEligibleDollars,r.excludedEscrowCents,
    r.owner.netTax,sale,used,b.californiaOwnerCredit-used,
    sale.income.taxes.netTax+b.franchise+b.electiveTax⟩

-- Input flags confirm the stated factual profile, full payment by
-- the original deadline where required and no cross-ownership.
-- Keep the two fiscal roll installments separate from income taxes.
def accept (q : Facts) := q.soleActiveShareholderOrdinaryQniAndWageBases &&
  q.excludesEmployerAndCompanyPayments && q.nonoverlappingCashOutlaysAndNoOtherTaxEvents &&
    q.wages ≥ 50000 && q.personalStateWithholding+q.employeeSDI ≤ q.wages

def file (q : Facts) : Except String Result := do
  if !accept q then throw "Review single owner, eligibility and distinct personal payments"
  let (a,x) ← includeBusiness (taxpayer q) q.company
  let h ← CountyCharge.file (roll q x)
  let z ← OptionalSales.connect (charges q x)
  if z.income.taxes.california.creditsUsed.pte.toNat > a.californiaOwnerCredit then
    throw "Reconcile the credit with this one owner"
  return collect a h z

theorem separate_liabilities (q : Facts) (r : Result) (ok : file q = .ok r) :
    accept q ∧ r.usedPteCredit+r.unabsorbedPte2025 = r.entity.californiaOwnerCredit ∧
    r.personalAndEntityIncomeTaxes = r.final.income.taxes.netTax+r.entity.franchise+r.entity.electiveTax ∧
    ∃ x h, includeBusiness (taxpayer q) q.company = .ok (r.entity,x) ∧
      CountyCharge.file (roll q x) = .ok h ∧ OptionalSales.connect (charges q x) = .ok r.final ∧
      r.securedBill = h.paid.bill ∧ r.eligiblePropertyDollars = h.paid.propertyEligibleDollars := by
  unfold file at ok
  split at ok <;> try contradiction
  rename_i t
  cases e : includeBusiness (taxpayer q) q.company with
  | error _ => simp [e,Bind.bind,Except.bind] at ok
  | ok pair =>
    obtain ⟨a,x⟩ := pair
    cases f : CountyCharge.file (roll q x) with
    | error _ => simp [e,f,Bind.bind,Except.bind] at ok
    | ok h =>
      cases g : OptionalSales.connect (charges q x) with
      | error _ => simp [e,f,g,Bind.bind,Except.bind] at ok
      | ok z =>
        simp only [e,f,g,Bind.bind,Except.bind] at ok
        split at ok <;> try contradiction
        rename_i le
        cases ok
        exact ⟨by simpa using t, pte_split _ _ (by simpa [collect] using le),rfl,x,h,rfl,f,g,rfl,rfl⟩
end TaxLaw.OwnerBill
