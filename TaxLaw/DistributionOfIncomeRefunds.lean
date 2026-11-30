import TaxLaw.TransferOfSCompanyEstimates
import TaxLaw.AdjudicatedTaxBenefits
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive BalanceOfFranchiseRefundQuestion where
  | ca19301 (facts : FranchiseExcess)
  | ca19302 (facts : FranchiseExcess)
  | ca19392 (facts : FranchiseExcess)
  | ca19431 (facts : FranchiseExcess)
  deriving Repr, ToJson, FromJson

def balanceOfFranchiseRefundPlan : BalanceOfFranchiseRefundQuestion → Plan Effect
  | .ca19301 x => franchiseDistributionRows "19301" x
  | .ca19302 x => franchiseDistributionRows "19302" x
  | .ca19392 x => franchiseDistributionRows "19392" x
  | .ca19431 x => franchiseDistributionRows "19431" x

abbrev balanceOfFranchiseRefundRule := readPlan balanceOfFranchiseRefundPlan
theorem balanceOfFranchiseRefund_cases (key : String) (x : BalanceOfFranchiseRefundQuestion) (v : Judgments Effect) :
    resolve (balanceOfFranchiseRefundRule key) x = some v ↔ permits (balanceOfFranchiseRefundRule key) x v :=
  prescribed_effect _ _ _

inductive DirectDepositDutiesQuestion where
  | ca19303 (facts : DepositInstructions)
  | ca19304 (facts : DepositInstructions)
  deriving Repr, ToJson, FromJson

def directDepositDutiesPlan : DirectDepositDutiesQuestion → Plan Effect
  | .ca19303 x => scholarshipRows "19303" x
  | .ca19304 x => scholarshipRows "19304" x

abbrev directDepositDutiesRule := readPlan directDepositDutiesPlan
theorem directDepositDuties_cases (key : String) (x : DirectDepositDutiesQuestion) (v : Judgments Effect) :
    resolve (directDepositDutiesRule key) x = some v ↔ permits (directDepositDutiesRule key) x v :=
  prescribed_effect _ _ _

inductive StateIncomePrepaymentsQuestion where
  | ca19002 (facts : IncomeAdvances)
  | ca19007 (facts : IncomeAdvances)
  | ca19307 (facts : IncomeAdvances)
  | ca19354 (facts : IncomeAdvances)
  | ca19362 (facts : IncomeAdvances)
  | ca19363 (facts : IncomeAdvances)
  | ca19364 (facts : IncomeAdvances)
  deriving Repr, ToJson, FromJson

def stateIncomePrepaymentsPlan : StateIncomePrepaymentsQuestion → Plan Effect
  | .ca19002 x => incomeAdvanceRows "19002" x
  | .ca19007 x => incomeAdvanceRows "19007" x
  | .ca19307 x => incomeAdvanceRows "19307" x
  | .ca19354 x => incomeAdvanceRows "19354" x
  | .ca19362 x => incomeAdvanceRows "19362" x
  | .ca19363 x => incomeAdvanceRows "19363" x
  | .ca19364 x => incomeAdvanceRows "19364" x

abbrev stateIncomePrepaymentsRule := readPlan stateIncomePrepaymentsPlan
theorem stateIncomePrepayments_cases (key : String) (x : StateIncomePrepaymentsQuestion) (v : Judgments Effect) :
    resolve (stateIncomePrepaymentsRule key) x = some v ↔ permits (stateIncomePrepaymentsRule key) x v :=
  prescribed_effect _ _ _

inductive EarlyIncomeEventQuestion where
  | ca19066 (facts : IncomeEventDate)
  | ca19351 (facts : IncomeEventDate)
  deriving Repr, ToJson, FromJson

def earlyIncomeEventPlan : EarlyIncomeEventQuestion → Plan Effect
  | .ca19066 x => earlyIncomeDateRows "19066" x
  | .ca19351 x => earlyIncomeDateRows "19351" x

abbrev earlyIncomeEventRule := readPlan earlyIncomeEventPlan
theorem earlyIncomeEvent_cases (key : String) (x : EarlyIncomeEventQuestion) (v : Judgments Effect) :
    resolve (earlyIncomeEventRule key) x = some v ↔ permits (earlyIncomeEventRule key) x v :=
  prescribed_effect _ _ _

inductive RefundOfIncomeAdvanceQuestion where
  | ca19355 (facts : ReturnedAdvance)
  | ca19361 (facts : ReturnedAdvance)
  deriving Repr, ToJson, FromJson

def refundOfIncomeAdvancePlan : RefundOfIncomeAdvanceQuestion → Plan Effect
  | .ca19355 x => returnedAdvanceRows "19355" x
  | .ca19361 x => returnedAdvanceRows "19361" x

abbrev refundOfIncomeAdvanceRule := readPlan refundOfIncomeAdvancePlan
theorem refundOfIncomeAdvance_cases (key : String) (x : RefundOfIncomeAdvanceQuestion) (v : Judgments Effect) :
    resolve (refundOfIncomeAdvanceRule key) x = some v ↔ permits (refundOfIncomeAdvanceRule key) x v :=
  prescribed_effect _ _ _

inductive SCompanyTransfersQuestion where
  | ca19365 (facts : CompanyTransfer)
  deriving Repr, ToJson, FromJson

def sCompanyTransfersPlan : SCompanyTransfersQuestion → Plan Effect
  | .ca19365 x => companyTransferRows "19365" x

abbrev sCompanyTransfersRule := readPlan sCompanyTransfersPlan
theorem sCompanyTransfers_cases (key : String) (x : SCompanyTransfersQuestion) (v : Judgments Effect) :
    resolve (sCompanyTransfersRule key) x = some v ↔ permits (sCompanyTransfersRule key) x v :=
  prescribed_effect _ _ _

inductive InvalidBenefitOrFeeQuestion where
  | ca19393 (facts : AdjudicatedBenefit)
  | ca19394 (facts : AdjudicatedBenefit)
  deriving Repr, ToJson, FromJson

def invalidBenefitOrFeePlan : InvalidBenefitOrFeeQuestion → Plan Effect
  | .ca19393 x => invalidPreferenceRows "19393" x
  | .ca19394 x => invalidPreferenceRows "19394" x

abbrev invalidBenefitOrFeeRule := readPlan invalidBenefitOrFeePlan
theorem invalidBenefitOrFee_cases (key : String) (x : InvalidBenefitOrFeeQuestion) (v : Judgments Effect) :
    resolve (invalidBenefitOrFeeRule key) x = some v ↔ permits (invalidBenefitOrFeeRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
