import TaxLaw.ResourcePropertyElections

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

def stateMineralRows (individual : Bool) (p : Extraction.Deposit) : List Finding :=
  let ok := Extraction.verified p && !(individual && p.corporate291)
  let effective := (Extraction.allowance true p).allowance
  [amountIf ok effective ++ reviewIf (!ok) "Check depletion interest, reserves, quotas, basis and §1231 treatment.",
   amountIf (ok && p.mineral == .oilShale) (Extraction.cost p),
   amountIf (ok && p.mineral == .coal) (Extraction.cost p),
   amountIf (ok && Extraction.well p.mineral) (Extraction.cost p)]

structure CompanyCoal where
  ownership : MineralPair
  first : Extraction.Deposit
  second : Extraction.Deposit
  entireOperatingIncomeBeforeDepletion : Nat
  -- Same homogeneous commodity and unit of account. Full-year CA
  -- franchise, no federal deduction for state taxes, no other
  -- differences or minimum tax adjustments.
  aggregationBasisUnitsAndIncomeVerifiedInBothJurisdictions : Bool
  deriving Repr, ToJson, FromJson
def mergedRock (a b : Extraction.Deposit) : Extraction.Deposit :=
  {a with
   adjustedMineralBasis := a.adjustedMineralBasis+b.adjustedMineralBasis,
   recoverableIncludingTaken := a.recoverableIncludingTaken+b.recoverableIncludingTaken,
   costUnitsTaken := a.costUnitsTaken+b.costUnitsTaken,
   grossExtraction := a.grossExtraction+b.grossExtraction,
   rentRoyaltyExpense := a.rentRoyaltyExpense+b.rentRoyaltyExpense,
   eligibleTaxableFromDeposit := a.eligibleTaxableFromDeposit+b.eligibleTaxableFromDeposit}
structure CoalTaxes where
  treatedAsOne : Bool
  federalDeposits : List Extraction.Depleted
  californiaDeposits : List Extraction.Depleted
  tax : CompanyTaxes
  deriving Repr, DecidableEq, ToJson
def coalReturns (x : CompanyCoal) : Option CoalTaxes := do
  let joined ← linkedMinerals x.ownership
  let a := x.first
  let b := x.second
  let family := a.mineral == .coal || a.mineral == .oilShale
  guard (x.aggregationBasisUnitsAndIncomeVerifiedInBothJurisdictions &&
    x.ownership.ownership == .operatingOther && x.ownership.sameMineralKind &&
    family && a.mineral == b.mineral && Extraction.verified a && Extraction.verified b &&
    a.corporate291 && b.corporate291 && x.entireOperatingIncomeBeforeDepletion ≤ 50000000 &&
    x.entireOperatingIncomeBeforeDepletion ≥ a.eligibleTaxableFromDeposit+b.eligibleTaxableFromDeposit)
  let deposits := if joined then [mergedRock a b] else [a,b]
  let us := deposits.map (Extraction.allowance false)
  let ca := deposits.map (Extraction.allowance true)
  -- Because these state allowances are cost only, neither an excess
  -- over basis nor a percentage-versus-cost ACE adjustment arises.
  let base := {Cases.company with operatingProfit := x.entireOperatingIncomeBeforeDepletion, stateDeduction := .paidOrAccrued 0}
  let amt := fun (xs : List Extraction.Depleted) => ((xs.map (·.allowance)).sum : Nat)
  let paid ← (Corp.calculate (Payout.gainCompany base (-(amt us:Int)) (-(amt ca:Int)))).toOption
  return ⟨joined,us,ca,companyTaxLines paid⟩
def pairedCoalRule (k : String) (x : CompanyCoal) : Option (Resolution CoalTaxes) :=
  if ["US:612","US:613","US:614","24831"].contains k then
    (coalReturns x).map (fun v => .onlyWhen true v v) else none
theorem pairedCoal_cases (k : String) (x : CompanyCoal) (v : CoalTaxes) :
    resolve (pairedCoalRule k) x = some v ↔ permits (pairedCoalRule k) x v :=
  prescribed_effect _ _ _
def neighboringPits (one : Bool) : CompanyCoal :=
  let a : Extraction.Deposit := ⟨.coal,none,100000,10,100,1000000,0,25000,true,true⟩
  ⟨mineElection one,a,{a with eligibleTaxableFromDeposit := 500000},525000,true⟩
def mineLiabilities (one : Bool) :=
  (coalReturns (neighboringPits one)).map (fun r => (r.tax.federalTax,r.tax.californiaTax))
set_option maxRecDepth 100000 in
theorem aggregation_relaxes_federal_income_limit :
    mineLiabilities true = some (68250,44642) ∧
    mineLiabilities false = some (86625,44642) := by constructor <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
