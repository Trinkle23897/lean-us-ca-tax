import TaxLaw.SaltLimits
namespace TaxLaw.OptionalSales
open Lean
open SALT

inductive EntityCharge where
  | part10Chapter10_5 | part10Chapter10_6 | part10Chapter10_7 | part11 | other
  deriving DecidableEq,Repr,ToJson,FromJson

theorem entity_bar (e : EntityCharge) :
    state (.entity (e != .other)) = .barred ↔ e ≠ .other := by
  cases e <;> simp [state]

theorem no_conformity :
    state .stateLocalForeignIncomeWarProfits = .barred ∧ state .salesElection = .barred ∧
    state .federal164b6 = .disapplied := ⟨rfl,rfl,rfl⟩

theorem property_or_profits (k : Authority) (localTax : k ≠ .other ∧ k ≠ .foreign)
    (sale : Option Bool) (instead : Bool) :
    classify k .real true false instead sale = .subjectTo164Limit ∧
    classify k .annualAdValoremPersonal true false instead sale = .subjectTo164Limit ∧
    classify k .real true true instead sale = .current ∧
    classify k .annualAdValoremPersonal true true instead sale = .current ∧
    classify k .warExcess true false instead sale = .subjectTo164Limit ∧
    (classify k .income true true instead sale = .neither ↔ instead) := by
  cases k <;> cases instead <;> simp_all [classify]

theorem other_tax (business : Bool) :
    classify .statePossessionSubdivisionDC .other true business false (some true) = .propertyCost ∧
    classify .statePossessionSubdivisionDC .other true business false (some false) = .reduceAmountRealized ∧
    (classify .foreign .other true business false none = .current ↔ business) := by
  cases business <;> simp [classify]

def propertyType (personal adValorem annual : Bool) : PaymentKind :=
  if !personal then .real else if adValorem && annual then .annualAdValoremPersonal else .other

theorem registration_charge (a b : Bool) :
    classify .statePossessionSubdivisionDC (propertyType true a b) true false false none
      = .subjectTo164Limit ↔ a ∧ b := by
  cases a <;> cases b <;> simp [classify,propertyType]

inductive Tax where
  | federalIncome3101or3201or3211or3402 | federalWarOrExcess
  | estateInheritanceLegacySuccessionOrGift | foreignOrPossessionProfits (claim901 : Bool)
  | chapter (number : String)
  | realTaxOfOther
  | self1401 (additional : Nat)
  | other
  deriving ToJson,Repr,FromJson

-- Double the amounts to retain half-dollars under §164(f).
def disallowedTwice (taxes : Nat) (k : Tax) :=
  denied (taxes*2) (match k with
    | .federalIncome3101or3201or3211or3402 => .federalIncomeIncludingPayroll 0
    | .federalWarOrExcess => .federalProfits
    | .estateInheritanceLegacySuccessionOrGift => .transferTaxes
    | .foreignOrPossessionProfits claim => .foreignOrPossessionIncome claim
    | .chapter n => .chapter n
    | .realTaxOfOther => .realAllocatedToOther
    | .self1401 extra => .federalIncomeIncludingPayroll (taxes-extra)
    | .other => .outsideList)

theorem payroll_exception (tax extra : Nat) (bounds : extra ≤ tax) :
    disallowedTwice tax (.self1401 extra) = tax+extra ∧
    federal (.selfEmployment tax extra) = .businessNotEmployment
      (tax*2-disallowedTwice tax (.self1401 extra)) ∧
    disallowedTwice tax .federalIncome3101or3201or3211or3402 = tax*2 := by
  simp only [disallowedTwice,denied,federal]; grind

theorem bars275 (tax : Nat) (ch : String) :
    disallowedTwice tax .federalWarOrExcess = tax*2 ∧
    disallowedTwice tax .estateInheritanceLegacySuccessionOrGift = tax*2 ∧
    disallowedTwice tax .realTaxOfOther = tax*2 ∧
    disallowedTwice tax (.chapter ch) =
      if ch ∈ ["37","41","42","43","44","45","46","50A","54"] then tax*2 else 0 := by
  simp [disallowedTwice,denied]

-- Only the unreimbursed payment shifts the permitted deduction
-- under §164(e). No converse for other cases is asserted here.
def companyExpense (permitted : Nat) (onShareholderInterest companyPays reimbursed : Bool)
    : Option Consequence :=
  if onShareholderInterest && companyPays && !reimbursed then
    some (federal (.paidForInterestAsShareholder permitted reimbursed)) else none

theorem company_only (n : Nat) (interest pays repaid : Bool) :
    companyExpense n interest pays repaid = some (.allocate n 0) ↔ interest ∧ pays ∧ ¬repaid := by
  simp [companyExpense,federal]; grind
end TaxLaw.OptionalSales
