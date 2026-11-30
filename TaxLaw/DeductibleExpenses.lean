import TaxLaw.ReadingEveryParagraph
import California.Year

namespace TaxLaw.IncomeDeductionsLaw
open Lean
open CodeConstructionLaw (Plan clause sentence readPlan Judgments decidePlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive Effect where
  | instruction (text : String)
  | dollars (amount : Nat)
  | signedDollars (amount : Int)
  | cents (amount : Nat)
  | date (day : California.Date)
  | count (n : Nat)
  | review (question : String)
  | fractionalDollars (numerator denominator : Nat)
  | rate (numerator denominator : Nat)
  deriving Repr, ToJson, DecidableEq

/-- Amount for a single expense, after allocation, in whole return dollars. -/
structure Expense where
  individual : Bool
  ordinary : Bool
  necessary : Bool
  paidOrIncurredThisYear : Bool
  produceOrCollectIncome : Bool
  manageConserveOrMaintain : Bool
  propertyHeldForIncome : Bool
  determineCollectOrRefundTax : Bool
  dollars : Nat
  deriving Repr, ToJson, FromJson

def incomeProperty (x : Expense) := x.manageConserveOrMaintain && x.propertyHeldForIncome
def meets212 (x : Expense) :=
  x.individual && x.ordinary && x.necessary && x.paidOrIncurredThisYear
def purposes212 (x : Expense) :=
  x.produceOrCollectIncome || incomeProperty x || x.determineCollectOrRefundTax
def beforeOtherLimits (x : Expense) :=
  if meets212 x && purposes212 x then x.dollars else 0

theorem overlapping_purposes (x : Expense) :
    beforeOtherLimits x ≤ x.dollars ∧
    (meets212 x → x.determineCollectOrRefundTax → beforeOtherLimits x = x.dollars) := by
  refine ⟨?_,?_⟩
  · unfold beforeOtherLimits
    split <;> omega
  · intro h t
    simp [beforeOtherLimits,purposes212,h,t]

structure PrivateExpense where
  personalLivingOrFamily : Bool
  firstLineAtAResidenceOfTaxpayer : Bool
  chargeOrTaxForBasicLocalService : Bool
  expresslyAllowedByChapter1 : Bool
  deriving Repr, ToJson, FromJson

def firstLine (person : Bool) (p : PrivateExpense) :=
  person && p.firstLineAtAResidenceOfTaxpayer && p.chargeOrTaxForBasicLocalService
def personalBar (person : Bool) (p : PrivateExpense) :=
  (p.personalLivingOrFamily || firstLine person p) && !p.expresslyAllowedByChapter1

theorem basic_charge_including_tax (p : PrivateExpense)
    (first : p.firstLineAtAResidenceOfTaxpayer) (localService : p.chargeOrTaxForBasicLocalService) :
    personalBar true p = !p.expresslyAllowedByChapter1 := by
  simp [personalBar,firstLine,first,localService]

structure PartItem where
  specifiedInVI : Bool
  specifiedInVII : Bool
  specifiedInVIII : Bool
  deniedUnderIX : Bool
  amountAfterSpecificLimits : Nat
  deriving Repr, ToJson, FromJson

structure MineralContract where
  dispositionOfCoalOrIronCoveredBy631 : Bool
  anyIncomeThisYearUnderContract : Bool
  makingAndAdministration : Nat
  preservingRetainedInterest : Nat
  adjustedDepletionBasisDisposedThisYear : Nat
  realizedUnderContract : Nat
  usedAgainst1231Gain : Nat
  deriving Repr, ToJson, FromJson

def contractExcess (x : MineralContract) :=
  x.makingAndAdministration + x.preservingRetainedInterest +
    x.adjustedDepletionBasisDisposedThisYear - x.realizedUnderContract
def remainingLoss (x : MineralContract) := contractExcess x - x.usedAgainst1231Gain

theorem no_double_mineral_loss (x : MineralContract) :
    remainingLoss x + min x.usedAgainst1231Gain (contractExcess x) = contractExcess x := by
  unfold remainingLoss
  omega

inductive ExpenseQuestion where
  | generalItems (item : PartItem)
  | individualItems (item : PartItem)
  | nonbusinessCosts (expense : Expense)
  | companyItems (item : PartItem)
  | nondeductible (item : PartItem)
  | privateUse (individual : Bool) (expense : PrivateExpense)
  | standingCrop (soldUnharvested treatedAs1231BusinessProperty attributableToProduction : Bool)
  | coalOrIron (contract : MineralContract)
  | wastingInterest (paidAsIncomeByStateDcPossessionOrForeignLaw lifeOrTerminable
      giftBequestOrInheritance diminutionDueToTime : Bool)
  deriving Repr, ToJson, FromJson

def expensePlan : ExpenseQuestion → Plan Effect
  | .generalItems i => sentence "US:161"
      (clause i.specifiedInVI i.deniedUnderIX (.dollars i.amountAfterSpecificLimits))
  | .individualItems i => sentence "US:211"
      (clause i.specifiedInVII i.deniedUnderIX (.dollars i.amountAfterSpecificLimits))
  | .nonbusinessCosts x => ⟨"US:212",[
      [clause (meets212 x ∧ purposes212 x) False (.dollars (beforeOtherLimits x))],
      [clause (meets212 x ∧ x.produceOrCollectIncome) False (.instruction "Income production or collection.")],
      [clause (meets212 x ∧ incomeProperty x) False (.instruction "Management, conservation or maintenance of income property.")],
      [clause (meets212 x ∧ x.determineCollectOrRefundTax) False (.instruction "Determination, collection or refund of tax.")]]⟩
  | .companyItems i => sentence "US:241"
      (clause i.specifiedInVIII i.deniedUnderIX (.dollars i.amountAfterSpecificLimits))
  | .nondeductible i => sentence "US:261" (clause i.deniedUnderIX False (.dollars 0))
  | .privateUse person p => ⟨"US:262",[
      [clause (p.personalLivingOrFamily ∨ firstLine person p) p.expresslyAllowedByChapter1 (.dollars 0)],
      [clause (firstLine person p) False (.instruction "Personal expense including taxes on basic local service.")]]⟩
  | .standingCrop sold business production => sentence "US:268"
      (clause (sold ∧ business ∧ production) False (.instruction "No production deduction in any year, including depreciation."))
  | .coalOrIron x => ⟨"US:272",[[
      clause x.dispositionOfCoalOrIronCoveredBy631 (¬x.anyIncomeThisYearUnderContract)
        (.instruction "Disallow contract and retained-interest expenditures."),
      clause (x.dispositionOfCoalOrIronCoveredBy631 ∧ 0 < contractExcess x)
        (¬x.anyIncomeThisYearUnderContract ∨ remainingLoss x = 0) (.dollars (remainingLoss x))]]⟩
  | .wastingInterest paid term gift time => sentence "US:273"
      (clause (paid ∧ term ∧ gift ∧ time) False (.instruction "No deduction from this income for time shrinkage."))

abbrev expenseEligibilityRule := readPlan expensePlan
theorem expenseEligibility_cases (k : String) (x : ExpenseQuestion) (v : Judgments Effect) :
    resolve (expenseEligibilityRule k) x = some v ↔ permits (expenseEligibilityRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
