import TaxLaw.BoardAdviceAndCivilClaims
import TaxLaw.RetailNonpaymentRelief
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive SalesActSafeguardsQuestion where
  | ca7081 (facts : RetailRights)
  | ca7083 (facts : TaxStay)
  | ca7084 (facts : Education)
  | ca7085 (facts : AnnualPackage)
  | ca7087 (facts : StaffMetric)
  | ca7088 (facts : ContactProgram)
  | ca7090 (facts : ProtestBeforeBoardOfficer)
  | ca7091 (facts : HearingCosts)
  | ca7092 (facts : Inquiry)
  deriving Repr, ToJson, FromJson

def salesActSafeguardsPlan : SalesActSafeguardsQuestion → Plan Effect
  | .ca7081 x => harrisIntentRows "7081" x
  | .ca7083 x => advocateRows "7083" "executive officer of the board" x
  | .ca7084 x => retailEducationRows "7084" x
  | .ca7085 x => retailReportRows "7085" x
  | .ca7087 x => quotas "7087" "the Government Code §15616 report" true x
  | .ca7088 x => contactRows "7088" true x
  | .ca7090 x => retailProtestRows "7090" x
  | .ca7091 x => hearingCostRows "7091" false false x
  | .ca7092 x => disciplineRows "7092" false false ["sales tax","use tax","sales and use tax"] x

abbrev salesActSafeguardsRule := readPlan salesActSafeguardsPlan
theorem salesActSafeguards_cases (key : String) (x : SalesActSafeguardsQuestion) (v : Judgments Effect) :
    resolve (salesActSafeguardsRule key) x = some v ↔ permits (salesActSafeguardsRule key) x v :=
  prescribed_effect _ _ _

inductive RetailActRemediesQuestion where
  | ca7056x6 (facts : InformationUse)
  | ca7094 (facts : LevyRelease)
  | ca7094x1 (facts : LevyGrounds)
  | ca7096 (facts : ChargeClaim)
  | ca7099 (facts : RetailInjury)
  | ca7099x1 (facts : BoardCommunication)
  deriving Repr, ToJson, FromJson

def retailActRemediesPlan : RetailActRemediesQuestion → Plan Effect
  | .ca7056x6 x => preparerRows "7056.6" 5 "Chapter 5 (§6451 ff.) of this part" x
  | .ca7094 x => releaseRows "7094" "CDTFA" x
  | .ca7094x1 x => propertyRows "7094.1" "6832" "7096" x
  | .ca7096 x => bankClaimRows "7096" x
  | .ca7099 x => retailInjuryRows "7099" x
  | .ca7099x1 x => boardCommunicationRows "7099.1" x

abbrev retailActRemediesRule := readPlan retailActRemediesPlan
theorem retailActRemedies_cases (key : String) (x : RetailActRemediesQuestion) (v : Judgments Effect) :
    resolve (retailActRemediesRule key) x = some v ↔ permits (retailActRemediesRule key) x v :=
  prescribed_effect _ _ _

inductive RetailActLatePaymentQuestion where
  | ca6593x5 (facts : SalesInterestError)
  | ca6596 (facts : SalesReliance)
  | ca6597 (facts : UnremittedSales)
  deriving Repr, ToJson, FromJson

def retailActLatePaymentPlan : RetailActLatePaymentQuestion → Plan Effect
  | .ca6593x5 x => salesErrorRows "6593.5" x
  | .ca6596 x => salesRelianceRows "6596" x
  | .ca6597 x => remittancePenaltyRows "6597" x

abbrev retailActLatePaymentRule := readPlan retailActLatePaymentPlan
theorem retailActLatePayment_cases (key : String) (x : RetailActLatePaymentQuestion) (v : Judgments Effect) :
    resolve (retailActLatePaymentRule key) x = some v ↔ permits (retailActLatePaymentRule key) x v :=
  prescribed_effect _ _ _

inductive RetailRewardCeilingsQuestion where
  | ca7060 (facts : SalesRewardProgram)
  deriving Repr, ToJson, FromJson

def retailRewardCeilingsPlan : RetailRewardCeilingsQuestion → Plan SalesReward
  | .ca7060 x => salesRewardRows "7060" x

abbrev retailRewardCeilingsRule := readPlan retailRewardCeilingsPlan
theorem retailRewardCeilings_cases (key : String) (x : RetailRewardCeilingsQuestion) (v : Judgments SalesReward) :
    resolve (retailRewardCeilingsRule key) x = some v ↔ permits (retailRewardCeilingsRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
