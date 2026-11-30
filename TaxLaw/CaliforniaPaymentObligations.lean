import TaxLaw.TimingStatePayments
import TaxLaw.RevisionOfJointTaxes
import TaxLaw.InstallmentAgreementTerms
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive IncomePaymentObligationsQuestion where
  | ca19001 (facts : IncomePaymentSite)
  | ca19009 (facts : TrustAccountNotice)
  | ca19008 (facts : InstallmentAccount)
  deriving Repr, ToJson, FromJson

def incomePaymentObligationsPlan : IncomePaymentObligationsQuestion → Plan Effect
  | .ca19001 x => incomePaymentSiteRows "19001" x
  | .ca19009 x => segregationOfCollectionsRows "19009" x
  | .ca19008 x => incomeInstallmentRows "19008" x

abbrev incomePaymentObligationsRule := readPlan incomePaymentObligationsPlan
theorem incomePaymentObligations_cases (key : String) (x : IncomePaymentObligationsQuestion) (v : Judgments Effect) :
    resolve (incomePaymentObligationsRule key) x = some v ↔ permits (incomePaymentObligationsRule key) x v :=
  prescribed_effect _ _ _

inductive JointIncomeTaxReliefQuestion where
  | ca19006 (facts : JointTaxAccount)
  deriving Repr, ToJson, FromJson

def jointIncomeTaxReliefPlan : JointIncomeTaxReliefQuestion → Plan RegionalEffect
  | .ca19006 x => jointRevisionRows "19006" x

abbrev jointIncomeTaxReliefRule := readPlan jointIncomeTaxReliefPlan
theorem jointIncomeTaxRelief_cases (key : String) (x : JointIncomeTaxReliefQuestion) (v : Judgments RegionalEffect) :
    resolve (jointIncomeTaxReliefRule key) x = some v ↔ permits (jointIncomeTaxReliefRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
