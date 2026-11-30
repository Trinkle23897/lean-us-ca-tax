import TaxLaw.StatementAndOtherRevenue
import TaxLaw.SubscriptionDuesAndRedemption

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive EarnedAndPrepaidIncomeQuery where
  | code451 (x : AnnualRevenueTiming)
  | code454 (x : DiscountAndSeriesE)
  | code455 (x : (EntityIncomeLaw.DeferredSubscription × Bool))
  | code456 (x : MembershipYear)
  | code458 (x : PeriodicalAccounts)
  deriving Repr, FromJson, ToJson

def annualReceiptAndPrepaymentsPlan : EarnedAndPrepaidIncomeQuery → Plan Effect
  | .code451 x => ⟨"US:451",yearlyRevenueRules x⟩
  | .code454 x => ⟨"US:454",annualDiscountAndMaturity x⟩
  | .code455 x => ⟨"US:455",federalSubscription x⟩
  | .code456 x => ⟨"US:456",membershipIncomeRules x⟩
  | .code458 x => ⟨"US:458",federalMerchandiseReturns x⟩

abbrev annualReceiptAndPrepaymentsRule := readPlan annualReceiptAndPrepaymentsPlan
theorem annualReceiptAndPrepayments_cases (k : String) (q : EarnedAndPrepaidIncomeQuery) (v : Judgments Effect) :
    resolve (annualReceiptAndPrepaymentsRule k) q = some v ↔ permits (annualReceiptAndPrepaymentsRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
