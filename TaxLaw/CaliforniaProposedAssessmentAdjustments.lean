import TaxLaw.ReturnedIncomeDeposits
import TaxLaw.OverstatedPayments
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive HeldTaxDepositsQuestion where
  | ca19041x5 (facts : DepositAccount)
  deriving Repr, ToJson, FromJson

def heldTaxDepositsPlan : HeldTaxDepositsQuestion → Plan TaxDepositEffect
  | .ca19041x5 x => taxDepositRows "19041.5" x

abbrev heldTaxDepositsRule := readPlan heldTaxDepositsPlan
theorem heldTaxDeposits_cases (key : String) (x : HeldTaxDepositsQuestion) (v : Judgments TaxDepositEffect) :
    resolve (heldTaxDepositsRule key) x = some v ↔ permits (heldTaxDepositsRule key) x v :=
  prescribed_effect _ _ _

inductive ExcessClaimedCreditsQuestion where
  | ca19052 (facts : AdjustedRefundClaim)
  | ca19054 (facts : CreditAdjustment)
  deriving Repr, ToJson, FromJson

def excessClaimedCreditsPlan : ExcessClaimedCreditsQuestion → Plan Effect
  | .ca19052 x => refundableAdjustmentRows "19052" x
  | .ca19054 x => unpaidEstimateRows "19054" x

abbrev excessClaimedCreditsRule := readPlan excessClaimedCreditsPlan
theorem excessClaimedCredits_cases (key : String) (x : ExcessClaimedCreditsQuestion) (v : Judgments Effect) :
    resolve (excessClaimedCreditsRule key) x = some v ↔ permits (excessClaimedCreditsRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
