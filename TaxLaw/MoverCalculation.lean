import TaxLaw.ParcelDeductions
namespace TaxLaw.RealLaw
open Lean
open California (Date)
-- One ordinary full-year CA resident sells the original home in 2025.
-- The sales price equals its full cash value and all reimbursements have
-- settled. Same-year adjustment factor is one. One wage, withholding and
-- already eligible mortgage interest, no foreign addbacks or overlap.
structure Mover where
  ownerYearEndAge : Nat
  wages : Nat
  withheldCA : Nat
  eligibleInterest : Nat
  move : Realty.Move
  sale : Home.Sale
  sharedYear : SALT.Transfer
  verifiedPersonalWholeSaleAndAllOtherItemsExcluded : Bool
  deriving ToJson,FromJson,Repr
def synced (x : Mover) :=
  x.verifiedPersonalWholeSaleAndAllOtherItemsExcluded &&
  x.move.sold == x.sale.sold && x.move.acquired.valid2025 &&
  x.move.bothInCalifornia && x.move.saleForConsideration && x.sale.grossProceeds > 0 &&
  x.move.ageAtSale ≤ x.ownerYearEndAge && x.ownerYearEndAge ≤ x.move.ageAtSale+1 &&
  x.move.originalAdjustedFullCash == x.sale.grossProceeds && x.sharedYear.isSeller &&
  x.sharedYear.sale == x.sale.sold && x.sale.acquired.stamp ≤ x.sharedYear.first.stamp &&
  x.sale.acquired.stamp ≤ x.move.originalOwnedOccupiedExemptOn.stamp &&
  (SALT.imputedPayment x.sharedYear).any (·.valid2025)
def beforeClosing (x : Mover) : SALT.Ledger :=
  ⟨true,x.withheldCA,[],0,0,none,.income,0,0,some x.sharedYear,0⟩
def filer (x : Mover) : Personal.Input :=
  let h := {California.Examples.worker with
     head := {age := x.ownerYearEndAge}
     wages := x.wages
     mortgageInterest := x.eligibleInterest}
  {base := {California.Examples.owner with household:=h}, localTaxes? := some (beforeClosing x)}
def listedSale (x : Mover) : Sale := ⟨.single,x.sale⟩
structure ClosingReport where
  transferredBase : TransferCost
  cashAllocation : Portion
  saleUS : Counts
  saleCA : Counts
  agi : Int
  capAnd5e : Nat × Nat
  statePropertyBeforeLimit : Nat
  usDeduction : Int
  stateDeduction : Int
  tax : Taxes
  deriving ToJson,Repr,DecidableEq
def column (x : Mover) (agi : Int) : FiveE := ⟨.single,agi,beforeClosing x⟩
def reportMove (x : Mover) (k : TransferCost) (n : Portion) (d : Home.Amounts) (y : Personal.Output) : ClosingReport :=
  let agi := y.federal.line.agi
  ⟨k,n,counts d.federal,counts d.california,agi,deduct5e (column x agi),stateColumn (beforeClosing x),
   y.federal.line.deduction,y.california.deduction,incomeTaxes y⟩
def taxMove (x : Mover) (k : TransferCost) (n : Portion) : Except String ClosingReport := do
  let (d,i) ← Home.includeSale (filer x) x.sale
  let y ← Personal.calculate i
  return reportMove x k n d y
def sellAndMove (x : Mover) : Except String ClosingReport := do
  if !synced x then throw "Verify one owner, age, dates, price, payment year, reimbursements and complete 2025 wage/interest inputs."
  let some t := transferred x.move | throw "Review §69.6 dwelling and dates."
  let some p := prorate x.sharedYear | throw "Review period and payment for §164(d)."
  taxMove x t p
theorem closing_trace (x : Mover) (v : ClosingReport) (ok : sellAndMove x = .ok v) :
    synced x ∧ ∃ t p, transferred x.move = some t ∧ prorate x.sharedYear = some p ∧ taxMove x t p = .ok v := by
  unfold sellAndMove at ok
  by_cases h : synced x
  · cases t : transferred x.move <;> cases p : prorate x.sharedYear <;> simp [h,t,p,throw,throwThe] at ok
    exact ⟨h,_,_,rfl,rfl,ok⟩
  · simp [h,Bind.bind,Except.bind,throw,throwThe] at ok
theorem sale_numbers (i : Personal.Input) (s : Home.Sale) (v : Home.Amounts × Personal.Input)
    (ok : Home.includeSale i s = .ok v) :
    Home.validate s i.base.household.filing = .ok () ∧
    v.1.federal = Home.compute s false ∧ v.1.california = Home.compute s true ∧
    v.2.localTaxes? = i.localTaxes? := by
  unfold Home.includeSale at ok
  dsimp only at ok
  cases a : Home.validate s i.base.household.filing <;> simp only [a,Bind.bind,Except.bind] at ok
  · cases ok
  split at ok
  · simp [throw,throwThe] at ok
  split at ok
  · simp [throw,throwThe] at ok
  cases ok
  exact ⟨rfl,rfl,rfl,rfl⟩
end TaxLaw.RealLaw
