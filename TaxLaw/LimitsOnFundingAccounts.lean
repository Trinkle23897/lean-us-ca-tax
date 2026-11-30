import TaxLaw.ConditionsForFundingRelief
import TaxLaw.InstallmentsAndLiquidity

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open EmployeePlan RetirementLaw California

/-- Installments and opening balances include interest to the valuation date.
    The accrued and current amounts include this year's normal growth. -/
structure StandardLedger where
  normalCost : Nat
  chargedApartFromNormal : Nat
  cashContributed : Nat
  creditedApartFromCash : Nat
  waiverCredit : Nat
  accruedIncludingNormal : Nat
  currentWithGrowth : Nat
  marketAssets : Nat
  actuarialAssetsBeforeCredits : Nat
  priorAssetAndCurrent : Nat × Nat
  calculationApproved : Bool
  deriving Repr, ToJson, FromJson

def standardBook (l : StandardLedger) (adjustedCash : Nat) : Book :=
  ⟨l.normalCost+l.chargedApartFromNormal,l.creditedApartFromCash+adjustedCash+l.waiverCredit,0⟩

def statutoryFundingCap (l : StandardLedger) :=
  let assets := l.actuarialAssetsBeforeCredits
  let primary := l.accruedIncludingNormal - min l.marketAssets assets
  let floor := (9*l.currentWithGrowth+9)/10 - assets
  max primary floor

def limitedDeficit (l : StandardLedger) (b : Book) :=
  min (deficit b) (statutoryFundingCap l)

def ledgerHeader (cooperative : Bool) (l : StandardLedger) (cash : Nat) (gap : Option Nat) : List Finding :=
  let b := standardBook l cash
  let rule := instructionIf true
  let years := fun (n : Nat) (words : String) => countIf true n ++ rule words
  let experience := if cooperative then 5 else 15
  let assumptions := if cooperative then 10 else 15
  List.flatten [[optionalAmount gap ++ reviewIf gap.isNone "Verify balances since first applicable year, accrued liabilities, normal cost, credits, amortizations and adjustments.",
   rule "Maintain funding standard account.",
   amountIf true b.charges,
   amountIf true l.normalCost,
   rule "Equal annual charges until amortized."],
    if cooperative then [years 40 "Opening unfunded past service for January 1, 1974 plans.",
      years 30 "Later opening unfunded amounts for plans before first post-2013 year."]
    else [years 15 "Opening unfunded past service of plans from 2008."],
    [years 15 "Net annual amendment increase.",
   years experience "Net annual experience loss.",
   years assumptions "Net annual actuarial assumption loss.",
   years experience "Prior waived deficiency.",
   years 5 "Prior alternative account switch credit.",
   years 20 "Historic §412(c)(7)(A)(i)(I) excluded contributions.",
   amountIf true b.credits,
   amountIf true cash,
   rule "Equal annual credits until amortized.",
   years 15 "Net annual amendment decrease.",
   years experience "Net annual experience gain.",
   years assumptions "Net annual assumption gain.",
   amountIf true l.waiverCredit,
   rule "Switching from alternative, credit excess of ordinary debit balance over alternative balance."],
    if cooperative then [] else [rule "Continue earlier §412 amortizations begun before 2008."],
    [rule "Apply regulatory grouping of amortizations.",
   rule "Combine using remaining periods.",
   rule "Offset debits and credits across schedules.",
   rule "Apply cost-consistent account interest except special rates."]]

def valuationPrinciples (cooperative : Bool) : List Finding :=
  let rule := instructionIf true
  [rule "Use plan funding method for costs, liabilities and experience.",
   rule "Reasonable, market-sensitive actuarial asset value allowed.",
   rule (if cooperative then "Permit regulatory dedication method for bond portfolio."
         else "May elect prescribed amortized value for qualifying performing debt."),
   rule "Use actuarial assumptions and methods satisfying both conditions.",
   rule "Each reasonable against experience and expectations.",
   rule "Collectively best estimate of future experience.",
   rule "Liability changes triggered externally may be deemed amendments.",
   rule "Social Security or other retirement benefits.",
   rule "§3121 wages or contribution base.",
   rule "Treat resulting change like plan amendment."]

def fullFundingRows (l : StandardLedger) (b : Book) : List Finding :=
  let n := statutoryFundingCap l
  let over := deficit b > n
  let market := l.marketAssets
  let book := l.actuarialAssetsBeforeCredits
  [instructionIf over "Unrestricted regular deficiency exceeds full funding cap.",
   amountIf over (deficit b-n),
   instructionIf over "Treat §(b)(2)(B) through (D) and (3)(B) bases as fully amortized.",
   amountIf true n,
   amountIf true l.accruedIncludingNormal ++ instructionIf true "If necessary compute under entry age normal.",
   amountIf true (min market book),
   amountIf true market,
   amountIf true book,
   shareIf true (9*l.currentWithGrowth-10*book) 10,
   shareIf true (9*l.currentWithGrowth) 10,
   amountIf true book,
   instructionIf true "Do not subtract funding credit balance for current-liability floor."]

def valuationTimingRows (l : StandardLedger) : List Finding :=
  let measure := l.priorAssetAndCurrent
  [instructionIf true "Value assets, liabilities and experience at least annually.",
   instructionIf true "Ordinary valuation within year or preceding month.",
   instructionIf (measure.1 ≥ measure.2) "Prior-year measurement date permitted.",
   instructionIf true "Actuarially update the information.",
   instructionIf (4*measure.1 ≥ 5*measure.2) "Prior-year switch threshold met."]

def basicFundingExample : StandardLedger :=
  ⟨95000,100000,75000,0,0,960000,1100000,950000,900000,(600000,650000),true⟩

theorem current_liability_floor_overrides_accrued :
    statutoryFundingCap basicFundingExample = 90000 ∧
    limitedDeficit basicFundingExample (standardBook basicFundingExample 75000) = 90000 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
