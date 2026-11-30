import TaxLaw.InsuranceDividendReading

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open BondLaw
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

-- Interest is one homogeneous slice. Expenses allocable to
-- excluded income are amounts distinct from the two insurer payments.
structure InsurerExpenses where
  lender : Counterparty
  market : Marketable
  contributedCashPrincipal : Bool
  contributedNote : Bool
  fiveYearsAfterAcquisition : Bool
  interest : Nat
  charges : PropertyCharges
  allocableToExcludedClasses : Nat
  protectedByExpressOverride : Nat
  deriving Repr, FromJson, ToJson

def insurerExpenseTotals (x : InsurerExpenses) :=
  x.allocableToExcludedClasses + x.charges.amount + x.interest
def expensesToInsurer (x : InsurerExpenses) (p : Insurers) (y : InsurerYear) : AffiliateLoan :=
  ⟨x.lender,x.market,x.contributedCashPrincipal,x.contributedNote,x.fiveYearsAfterAcquisition,
   x.interest,p,y.groupRisks?⟩
def deniedInsurerExpense (x : InsurerExpenses) (book : InsuranceLedger) : Option QMoney := do
  guard (x.protectedByExpressOverride ≤ x.allocableToExcludedClasses &&
    x.market.publicPrincipalInsurersHold ≤ x.market.noninsurerMembersPublicOutstanding)
  let (p,y) ← insurerBook book
  let denied ← insurerCost (expensesToInsurer x p y)
  let other := x.allocableToExcludedClasses - x.protectedByExpressOverride + expenseToCarrier x.charges
  return EnterpriseLaw.reported (other + moneyOfFraction denied)

def insurerExpenseRows (x : InsurerExpenses) (book : InsuranceLedger) : List Finding :=
  let amount := deniedInsurerExpense x book
  let valid := amount.isSome
  let (ratios,current) := (insurerBook book).getD (onlyOne 0,⟨0,0,none,1⟩)
  let loan := expensesToInsurer x ratios current
  let interest := valid && affiliated x.lender && x.interest > 0
  let market := qualifyingDebt x.market
  let direct := interest && !market
  let p := x.charges
  let property := valid && affiliated p.provider
  [amountIf (x.protectedByExpressOverride ≤ x.allocableToExcludedClasses)
     (x.allocableToExcludedClasses-x.protectedByExpressOverride) ++
     instructionIf (x.allocableToExcludedClasses > 0) "Allocate even in a year without receipts from the excluded class.",
   instructionIf (interest || property) "An affiliated insurer would include the amount if subject to California income or franchise tax.",
   insuranceAmount interest (moneyOfFraction ((insurerCost loan).getD (0,1))),
   amountIf (direct && x.contributedCashPrincipal) x.interest,
   amountIf (direct && x.contributedNote) x.interest,
   ratioIf (interest && market) x.market.publicPrincipalInsurersHold x.market.noninsurerMembersPublicOutstanding,
   instructionIf (interest && x.market.availableToGeneralPublic && x.market.qualifiedNationalInvestmentGradeRating)
     "Public debt rated investment grade by a nationally recognized agency.",
   amountIf (direct && x.fiveYearsAfterAcquisition) x.interest,
   insuranceAmount interest (x.interest * (1 - dividendWeight ratios)),
   insuranceAmount interest (x.interest * affiliateShare current.groupRisks?),
   amountIf property (expenseToCarrier p),
   amountIf (property && p.groupPropertyTransferredAtRealizedUnrecognizedGainIncluding24465) p.amount,
   amountIf (property && p.purchasedWithNoninsurerCapitalThroughAnyInsurer) p.amount,
   insuranceAmount valid (moneyOfFraction (amount.getD (0,1))) ++
     instructionIf valid "Apply only the largest overlapping disallowance to each insurer charge, even without a dividend." ++
     reviewIf (!valid) "Resolve insurer histories, asset attribution, public debt and other statutory protections.",
   instructionIf (x.lender.same25105Group || p.provider.same25105Group) "Group under §25105.",
   instructionIf (x.lender.articleXIII28EvenIfOutsideState || p.provider.articleXIII28EvenIfOutsideState)
     "Apply Article XIII §28 including insurers operating outside California."]

inductive StatutoryInsurance where
  | dividends24410 (x : InsurerReceipt)
  | costs24425 (x : InsurerExpenses) (ledger : InsuranceLedger)
  deriving Repr, FromJson, ToJson
def insuranceStatementsPlan : StatutoryInsurance → Plan Effect
  | .dividends24410 x => ⟨"24410",insuranceReceiptRows x⟩
  | .costs24425 x f => ⟨"24425",insurerExpenseRows x f⟩
abbrev insuranceStatementsRule := readPlan insuranceStatementsPlan
theorem insuranceStatements_cases (k : String) (q : StatutoryInsurance) (v : Judgments Effect) :
    resolve (insuranceStatementsRule k) q = some v ↔ permits (insuranceStatementsRule k) q v :=
  prescribed_effect _ _ _

theorem insurer_market_limit_is_strict (x : Marketable)
    (h : 10*x.publicPrincipalInsurersHold = x.noninsurerMembersPublicOutstanding) :
    qualifyingDebt x = false := by simp [qualifyingDebt,h]

theorem two_percentage_bars_overlap (x : AffiliateLoan) (h : ratiosReady x) :
    (x.paidOrIncurred : Rat) * deniedRatio x =
      max (x.paidOrIncurred*affiliateShare x.memberExposure?)
          (x.paidOrIncurred*(1-dividendWeight x.ratios)) :=
  (largest_not_sum x h).1
end TaxLaw.CorporateEarningsLaw
