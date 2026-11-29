import TaxLaw.PrintedEffect
import TaxLaw.CountyRemittance
import TaxLaw.OptionalCases
import TaxLaw.IntegrationChecks
namespace TaxLaw.OwnerBill
open Lean
open Quoted
/-! One US citizen, age 35, full-year CA resident with one W-2 job,
  no dependents, no other income. Entirely CA active sole-shareholder
  S business. One secured roll. The personal ledger excludes employer
  taxes, entity payments and any amount still in escrow. -/
open PassThrough

structure Facts where
  wages : Nat
  personalStateWithholding : Nat
  employeeSDI : Nat
  company : SoleBusiness
  plan : CountyCharge.Plan
  remitted : List Parcel.Remitted
  escrowCents : Nat
  sales : OptionalSales.Record
  paid : OptionalSales.Paid
  soleActiveShareholderOrdinaryQniAndWageBases : Bool
  excludesEmployerAndCompanyPayments : Bool
  nonoverlappingCashOutlaysAndNoOtherTaxEvents : Bool
  deriving Repr,ToJson,FromJson

def taxpayer (q : Facts) : Personal.Input :=
  {Cases.baseline with base := {Cases.baseline.base with
      household := {California.Examples.worker with wages := q.wages}}}

def personal (q : Facts) : SALT.Ledger :=
  ⟨q.excludesEmployerAndCompanyPayments,q.personalStateWithholding,[],q.employeeSDI,0,none,
     .income,0,0,none,0⟩

def roll (q : Facts) (x : Personal.Input) : CountyCharge.RollAndPayments :=
  ⟨q.plan,{x with localTaxes? := some (personal q)},q.remitted,q.escrowCents,
     q.nonoverlappingCashOutlaysAndNoOtherTaxEvents⟩

def charges (q : Facts) (x : Personal.Input) : OptionalSales.Connected :=
  let l := Parcel.addProperty q.remitted (personal q)
  ⟨{taxpayer := {x with localTaxes? := some l},sales := q.sales},q.paid⟩

def outlay (b : SoleBusiness) := b.deductibleFranchiseTaxPaid+b.deductiblePtePaid

theorem three_accounts (q : Facts) (method : SALT.Election) :
    let stateTax := q.personalStateWithholding+q.employeeSDI
    let property := Parcel.paidDollars q.remitted
    let counted := SALT.split {Parcel.addProperty q.remitted (personal q) with election := method}
    counted.incomePaid = stateTax ∧ counted.domesticProperty = property ∧
      counted.federalBeforeCap = property+SALT.chosen stateTax method ∧
      counted.stateBeforeLimit = property := by
  simp [SALT.split,SALT.paid2025,SALT.estimates,personal,Parcel.addProperty]

theorem no_entity_on_schedule_a (q : Facts) (b : SoleBusiness) (held : Nat) :
    let q' := {q with company := b, escrowCents := held}
    Parcel.addProperty q'.remitted (personal q') = Parcel.addProperty q.remitted (personal q) := rfl
end TaxLaw.OwnerBill
