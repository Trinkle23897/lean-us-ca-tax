import TaxLaw.CoverdellDifferences
import TaxLaw.TaxOnUnrelatedReturns

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive OrganizationIncomeEvent where
  | tax23707 (x : TaxLaw.EntityIncomeLaw.StateExit)
  | tax23708 (x : StateCharterReview)
  | tax23709 (x : TaxLaw.EntityIncomeLaw.PrivateStatus × List TaxLaw.EntityIncomeLaw.SupportItem)
  | tax23712 (x : EducationReport)
  | tax23731 (x : TaxLaw.EntityIncomeLaw.Status23731 × Nat)
  | tax23732 (x : StateExemptTrades)
  | tax23734 (x : TaxLaw.EntityIncomeLaw.Activity)
  | tax23735 (x : TaxLaw.EntityIncomeLaw.DebtLaw × TaxLaw.TaxExempt.Financed)
  | tax23736 (x : TaxLaw.EntityIncomeLaw.UnderReview)
  | tax23736z1 (x : TaxLaw.EntityIncomeLaw.Proposed × Option TaxLaw.EntityIncomeLaw.PlanLoan)
  | tax23737 (x : TaxLaw.EntityIncomeLaw.HeldIncome)
  deriving Repr, FromJson, ToJson

def charteredExemptUsesPlan : OrganizationIncomeEvent → Plan Effect
  | .tax23707 x => ⟨"23707",charitableDisposition x⟩
  | .tax23708 x => ⟨"23708",stateInstrument x⟩
  | .tax23709 x => ⟨"23709",foundationSupport x⟩
  | .tax23712 x => ⟨"23712",planForEducation x⟩
  | .tax23731 x => ⟨"23731",unrelatedTaxpayers x⟩
  | .tax23732 x => ⟨"23732",stateSeparateIncome x⟩
  | .tax23734 x => ⟨"23734",stateTradeTest x⟩
  | .tax23735 x => ⟨"23735",stateFinancingException x⟩
  | .tax23736 x => ⟨"23736",planTransactionsScope x⟩
  | .tax23736z1 x => ⟨"23736.1",trustPlanRows x⟩
  | .tax23737 x => ⟨"23737",accumulationByCharity x⟩

abbrev charteredExemptUsesRule := readPlan charteredExemptUsesPlan
theorem charteredExemptUses_cases (k : String) (q : OrganizationIncomeEvent) (v : Judgments Effect) :
    resolve (charteredExemptUsesRule k) q = some v ↔ permits (charteredExemptUsesRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
