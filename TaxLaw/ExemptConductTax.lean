import TaxLaw.ExpenditureResponsibility

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

/-- Amounts from distinct acts. Participants jointly liable for the same
    charge are counted once. The annual distribution tax is computed apart. -/
structure FoundationConduct where
  institution : CharityAccount
  insiderDeals : List InsiderAct
  investments : List FoundationRisk
  expenditures : List FoundationExpense
  deriving Repr, ToJson, FromJson

structure ConductBills where
  deals : List CharityDuty.Conduct
  risky : List CharityDuty.Charges
  spending : List CharityDuty.Spending
  entityDueCents : Nat
  transactingPersonsDueCents : Nat
  managersDueCents : Nat
  deriving Repr, DecidableEq, ToJson

def computeConductBills (x : FoundationConduct) : Option ConductBills := do
  let account := x.institution
  let scope ← determineFoundation account
  let foreign := account.investment.foreign.isSome && account.investment.substantiallyAllSupportForeign
  let applies := fun n => !foreign && (account.privateFoundation || scope.provisionsViaTrust.contains n)
  let deals ← (if applies 4941 then x.insiderDeals else []).mapM priceInsider
  let risky ← (if applies 4944 then x.investments else []).mapM jeopardyTax
  let grants ← x.expenditures.mapM (fun g => charitableExpense {g with
    privateFoundation := applies 4945,otherwiseExempt501c3 := !foreign && g.otherwiseExempt501c3})
  let insider := deals.filterMap (·.levy)
  let own := risky ++ grants.filterMap (·.levy)
  return ⟨deals,risky,grants,(own.map (·.principalRemainingCents)).sum,
    (insider.map (·.principalRemainingCents)).sum,((own++insider).map (·.managersRemainingCents)).sum⟩

def assetsOfCharity (split : Bool) : FoundationConduct :=
  ⟨foundationScenario split false,[officialTravelBill 626],[assetReinvested true],[politicalGrant false]⟩

theorem qualified_trust_excludes_jeopardy :
    (computeConductBills (assetsOfCharity true)).map (fun r =>
      (r.deals.length,r.risky.length,r.spending.length)) = some (1,0,1) := by decide +kernel

def conductBillsRule (k : String) (x : FoundationConduct) : Option (Resolution ConductBills) := do
  guard (["US:4941","US:4944","US:4945","US:4955"].contains k)
  let r ← computeConductBills x
  return .onlyWhen true r r

theorem conductBills_exact (k : String) (x : FoundationConduct) (r : ConductBills) :
    resolve (conductBillsRule k) x = some r ↔ permits (conductBillsRule k) x r :=
  prescribed_effect _ _ _

inductive ConductQuestion where
  | self (facts : InsiderAct)
  | risk (facts : FoundationRisk)
  | expenditure (facts : FoundationExpense)
  | campaign (facts : FoundationExpense)
  deriving Repr, ToJson, FromJson

def foundationConductPlan : ConductQuestion → Plan TradeEffect
  | .self x => ⟨"US:4941",insiderRows x⟩
  | .risk x => ⟨"US:4944",riskRows x⟩
  | .expenditure x => ⟨"US:4945",foundationExpenseRows x⟩
  | .campaign x => ⟨"US:4955",politicalExpenseRows x⟩

abbrev foundationConductRule := readPlan foundationConductPlan
theorem foundationConduct_cases (k : String) (x : ConductQuestion) (v : Judgments TradeEffect) :
    resolve (foundationConductRule k) x = some v ↔ permits (foundationConductRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
