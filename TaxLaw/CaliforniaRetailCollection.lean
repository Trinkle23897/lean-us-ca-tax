import TaxLaw.CaliforniaMerchandiseRefunds
import TaxLaw.UnlicensedRetailSales
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive LiabilityAtSuccessionQuestion where
  | ca6814 (facts : SuccessorDemand)
  | ca6829 (facts : Merchants.Closed)
  | ca6829x5 (facts : ShellDebt)
  deriving Repr, ToJson, FromJson

def liabilityAtSuccessionPlan : LiabilityAtSuccessionQuestion → Plan RegionalEffect
  | .ca6814 x => buyerDemandRows "6814" x
  | .ca6829 x => closedBusinessRows "6829" x
  | .ca6829x5 x => shellDebtRows "6829.5" x

abbrev liabilityAtSuccessionRule := readPlan liabilityAtSuccessionPlan
theorem liabilityAtSuccession_cases (key : String) (x : LiabilityAtSuccessionQuestion) (v : Judgments RegionalEffect) :
    resolve (liabilityAtSuccessionRule key) x = some v ↔ permits (liabilityAtSuccessionRule key) x v :=
  prescribed_effect _ _ _

inductive SalesCollectionTermsQuestion where
  | ca6832 (facts : ExciseInstallment)
  | ca6833 (facts : Demand)
  | ca6834 (facts : EmployerService)
  | ca6902x4 (facts : ReturnsAndCollectionLaw.TollTest)
  | ca6964 (facts : ErrorInterest)
  deriving Repr, ToJson, FromJson

def salesCollectionTermsPlan : SalesCollectionTermsQuestion → Plan Effect
  | .ca6832 x => planRows "6832" "6565" true .removesTermination x
  | .ca6833 x => costRecoveryRows "6833" "tax" false x
  | .ca6834 x => employerServiceRows "6834" "CDTFA" 2024 x
  | .ca6902x4 x => disabilityRows "6902.4" "6902" x
  | .ca6964 x => graceRows "6964" "6961" x

abbrev salesCollectionTermsRule := readPlan salesCollectionTermsPlan
theorem salesCollectionTerms_cases (key : String) (x : SalesCollectionTermsQuestion) (v : Judgments Effect) :
    resolve (salesCollectionTermsRule key) x = some v ↔ permits (salesCollectionTermsRule key) x v :=
  prescribed_effect _ _ _

inductive RefundNoticeWaiverQuestion where
  | ca6933 (facts : LiteralLaw.CourtSteps)
  deriving Repr, ToJson, FromJson

def refundNoticeWaiverPlan : RefundNoticeWaiverQuestion → Plan RefundActionResult
  | .ca6933 x => refundNoticeRows "6933" (.waiver 6901) x

abbrev refundNoticeWaiverRule := readPlan refundNoticeWaiverPlan
theorem refundNoticeWaiver_cases (key : String) (x : RefundNoticeWaiverQuestion) (v : Judgments RefundActionResult) :
    resolve (refundNoticeWaiverRule key) x = some v ↔ permits (refundNoticeWaiverRule key) x v :=
  prescribed_effect _ _ _

inductive SalesRepaymentRemediesQuestion where
  | ca6902x2 (facts : PropertyCreditClaim)
  | ca6903 (facts : VendorRefund)
  | ca6909 (facts : SmogAccount)
  | ca6961 (facts : RetailRecoupment)
  | ca7153x6 (facts : SuppressionEvidence)
  | ca7155 (facts : RetailNonregistration)
  deriving Repr, ToJson, FromJson

def salesRepaymentRemediesPlan : SalesRepaymentRemediesQuestion → Plan RegionalEffect
  | .ca6902x2 x => propertyCreditRows "6902.2" x
  | .ca6903 x => vendorRefundRows "6903" x
  | .ca6909 x => smogAccountRows "6909" x
  | .ca6961 x => certifiedRecoveryRows "6961" x
  | .ca7153x6 x => retailSuppressionRows "7153.6" x
  | .ca7155 x => permitPenaltyRows "7155" x

abbrev salesRepaymentRemediesRule := readPlan salesRepaymentRemediesPlan
theorem salesRepaymentRemedies_cases (key : String) (x : SalesRepaymentRemediesQuestion) (v : Judgments RegionalEffect) :
    resolve (salesRepaymentRemediesRule key) x = some v ↔ permits (salesRepaymentRemediesRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
