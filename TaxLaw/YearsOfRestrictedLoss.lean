import TaxLaw.FederalRateYears
import TaxLaw.StateSuspensions
import TaxLaw.AllowanceLimits

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open CarryLaw (PauseYear Incomes Freeze)

-- One loss vintage, potentially denied in more than one year of a freeze.
def extensionPerBlock (f : Freeze) (origin : Nat) (claims : List PauseYear) :=
  if claims.any (fun q => q.origin==origin && (CarryLaw.stay f false q).1>0)
    then CarryLaw.yearsExtra f origin else 0

theorem extensions_do_not_repeat (f : Freeze) (loss : Nat) (a b : List PauseYear) :
    extensionPerBlock f loss (a++b) = max (extensionPerBlock f loss a) (extensionPerBlock f loss b) := by
  simp only [extensionPerBlock, List.any_append]
  split <;> split <;> split <;> simp_all

def componentsOfBusiness (a : Bool) (x : Incomes) : List EstimateLine :=
  let comp := fun (n : Int) => [clause a False (.signedDollars n)]
  [comp x.tradeDirectAndThroughPS,comp x.rentalNet,comp x.farmingNet]

def throughRecession (q : PauseYear) : List EstimateLine :=
  let active := CarryLaw.within .recession q.claimYear
  let v := CarryLaw.stay .recession false q
  let rate := fun (n : Nat) => numbers (v.1>0 && v.2==n) n
  let carry := active && CarryLaw.exempt08 false q
  let means := CarryLaw.meansTest false q.incomes
  let smallA := active && q.claimYear<2010 && means.1<500000
  let smallB := active && q.claimYear≥2010 && means.2<300000
  let allowed := q.availableWithoutSuspension - v.1
  [baseLine active v.1,numbers (v.1>0) v.2,rate 1,rate 2,rate 3,rate 4,
   baseLine carry allowed,baseLine (smallA || smallB) allowed,baseLine smallA allowed] ++
    componentsOfBusiness (active && q.claimYear<2010) q.incomes ++ [baseLine smallB allowed]

def millionTest (f : Freeze) (q : PauseYear) : List EstimateLine :=
  let active := CarryLaw.within f q.claimYear
  let v := CarryLaw.stay f false q
  let rate := fun (n : Nat) => numbers (v.1>0 && v.2==n) n
  let means := CarryLaw.meansTest false q.incomes
  let below := fun (x : Int) => active && x<1000000
  let allowed := q.availableWithoutSuspension - v.1
  [baseLine active v.1 ++ baseLine (active && q.protectedDisaster) allowed,numbers (v.1>0) v.2,
   rate 1,rate 2,rate 3,baseLine (below means.1 || below means.2) allowed,
   baseLine (below means.1) allowed,baseLine (below means.2) allowed,
   taxLine active "Use both individual means tests",[clause active False (.signedDollars means.1)]] ++
    componentsOfBusiness active q.incomes ++
   [[clause active False (.signedDollars means.2)],taxLine active "Include partnership and S corporation activity"]

def throughPandemic (q : PauseYear) :=
  millionTest .pandemic q ++ [taxLine (q.claimYear ≥ 2022) "Amended end of suspension operative"]

def throughBudget (q : PauseYear) :=
  let release := fun (n : Nat) =>
    baseLine (q.claimYear==n && q.sufficientFundsDeterminedByMay14 && q.annualBudgetRelease)
       q.availableWithoutSuspension
  millionTest .recent q ++ [release 2025,release 2026]

def budgetFreeze (rental : Int) : PauseYear :=
  let q := CarryLaw.nearOne 2025
  {q with incomes := {q.incomes with rentalNet := rental}}

theorem one_dollar_of_rent :
    CarryLaw.stay .recent false (budgetFreeze 19999) = (0,0) ∧
    CarryLaw.stay .recent false (budgetFreeze 20000) = (60000,3) ∧
    extensionPerBlock .recent 2023 [budgetFreeze 20000,{(budgetFreeze 20000) with claimYear := 2026}] = 3 ∧
    CarryLaw.stay .recent false {(budgetFreeze 20000) with annualBudgetRelease := true} = (0,0) :=
  by decide +kernel

deriving instance Repr,ToJson,FromJson for Expense.Connection

inductive HousingAllowance where
  | none | military | excludedParsonage107
  deriving DecidableEq, Repr, ToJson, FromJson

structure ExemptDebtCost where
  allocation : Expense.Connection
  allocableCost : Nat
  shortUsedForExemptObligations : Bool
  cashCollateral : Bool
  receivesMaterialEarnings : Bool
  residenceInterestOrPropertyTax : Bool
  allowanceIsSoleReason : HousingAllowance
  deriving Repr, ToJson, FromJson

def exemptCost (q : ExemptDebtCost) : Expense.Exemption :=
  let short := q.allocation==.shortSalePayment || q.allocation==.shortSaleUseOfCollateral
  let kind := if short && !q.shortUsedForExemptObligations then .other else q.allocation
  ⟨kind,q.allocableCost,q.residenceInterestOrPropertyTax && q.allowanceIsSoleReason != .none,
    q.cashCollateral && !q.receivesMaterialEarnings⟩

def california265 (q : ExemptDebtCost) : List EstimateLine :=
  let x := exemptCost q
  let n := if Expense.spared x then 0 else x.allocated
  let d := fun (a : Bool) => baseLine a n
  let sale := x.connection==.shortSalePayment
  let security := x.connection==.shortSaleUseOfCollateral
  let short := sale || security
  let debt := x.connection==.carryExemptObligations || short
  let cash := sale && x.postedCashEarningNoMaterialIncome
  let protectedHome := x.homeInterestOrTaxesSolelyBecauseOfMilitaryOrParsonageAllowance
  [taxLine true "Use state disallowance instead of section 265",d (x.connection != .other),
   d (x.connection==.whollyExemptNoninterest || x.connection==.section212ForExemptInterest),
   d debt,d (x.connection==.carrySharesDistributingExemptDividends),d debt,d short,d sale,d security,
   d cash,taxLine (sale && q.cashCollateral) "Cash provided",
   taxLine (sale && !q.receivesMaterialEarnings) "No material return on cash",
   d cash,d protectedHome,d (protectedHome && q.allowanceIsSoleReason==.military),
   d (protectedHome && q.allowanceIsSoleReason==.excludedParsonage107)]

def exemptLoanSample : ExemptDebtCost := ⟨.shortSalePayment,3000,true,true,false,false,.none⟩

theorem collateral_user_separate :
    Expense.spared (exemptCost exemptLoanSample) ∧
    ¬Expense.spared (exemptCost {exemptLoanSample with allocation := .shortSaleUseOfCollateral}) :=
  by decide +kernel

end TaxLaw.IncomeDeductionsLaw
