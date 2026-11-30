import TaxLaw.OtherFuelRefunds
import TaxLaw.BusinessJointBooks

namespace TaxLaw.BusinessCreditsLaw
open Lean
open ReturnsAndCollectionLaw (resolve permits prescribed_effect Resolution)

structure FuelFiling where
  income : JointBusiness
  fuel : FuelUseYear
  /-- Federal and state deduction, basis and any income inclusion
      already reflect fuel recoveries. Exclude the current §34 credit
      from all income-tax payment and credit inputs. -/
  incomeEffectsChecked : Bool
  deriving Repr, ToJson, FromJson

structure TaxAndFuel where
  excise : FuelAnnualReceipt
  income : JointCreditResult
  deriving Repr, DecidableEq, ToJson

def creditFuelOnce (v : JointCreditResult) (n : Nat) : JointCreditResult :=
  let owner := v.owner.map fun a => {a with settlement := a.settlement.map (fun (f,c) => (f-n,c))}
  {v with owner,usNetTax := v.usNetTax-n,combinedNetTax := v.combinedNetTax-n}

def postFuelClaim (q : FuelFiling) : Option TaxAndFuel := do
  guard (q.incomeEffectsChecked && q.fuel.person == .incomeTaxpayer)
  let v ← fileBusinessReturn q.income
  let amounts ← fuelYearAmounts q.fuel
  return ⟨amounts,creditFuelOnce v amounts.credit34Dollars⟩

def fuelFilingRule (k : String) (q : FuelFiling) : Option (Resolution TaxAndFuel) := do
  guard (k == "US:34" || (fuelLines q.fuel).any fun f => k == "US:" ++ toString (recoveryProvision f.fuelUse))
  let v ← postFuelClaim q
  return .onlyWhen true v v

theorem fuelFiling_exact (k : String) (q : FuelFiling) (v : TaxAndFuel) :
    resolve (fuelFilingRule k) q = some v ↔ permits (fuelFilingRule k) q v :=
  prescribed_effect _ _ _

def farmStation (enough : Bool) : FuelFiling :=
  ⟨.company Cases.company .standard ⟨[],[],[],true⟩,ordinaryGasYear enough,true⟩

set_option maxRecDepth 100000 in
theorem quarter_changes_form4136 :
    let account := fun b => (postFuelClaim (farmStation b)).map (fun v =>
      (v.excise.credit34Dollars,v.income.usNetTax,v.income.caNetTax))
    account true = some (183,18961,8840) ∧ account false = some (933,18211,8840) := by decide +kernel

end TaxLaw.BusinessCreditsLaw
