import TaxLaw.AssumingRetailerPayment
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive DirectUsePaymentQuestion where
  | ca7051x3v1998151 (facts : DirectUseRequest)
  | ca7051x3v20262319 (facts : DirectUseRequest)
  | ca6009x5 (facts : DigitalAssessment)
  | ca6052 (facts : DigitalDeal)
  | ca6201x55 (facts : DigitalDeal)
  deriving Repr, ToJson, FromJson

def directUsePaymentPlan : DirectUsePaymentQuestion → Plan PaymentEffect
  | .ca7051x3v1998151 x => directPermitRows "CA:7051.3@RTC7051.3.1998151" false x
  | .ca7051x3v20262319 x => directPermitRows "CA:7051.3@RTC7051.3.20262319" true x
  | .ca6009x5 x => installationRows "6009.5" x
  | .ca6052 x => digitalShiftRows "6052" true x
  | .ca6201x55 x => digitalShiftRows "6201.55" false x

abbrev directUsePaymentRule := readPlan directUsePaymentPlan
theorem directUsePayment_cases (key : String) (x : DirectUsePaymentQuestion) (v : Judgments PaymentEffect) :
    resolve (directUsePaymentRule key) x = some v ↔ permits (directUsePaymentRule key) x v :=
  prescribed_effect _ _ _

inductive AssumedRetailLiabilityQuestion where
  | ca7051x1 (facts : RetailerDirectPay)
  | ca7051x2 (facts : RetailerDirectPay)
  | ca7051x5 (facts : MixedGrocer)
  deriving Repr, ToJson, FromJson

def assumedRetailLiabilityPlan : AssumedRetailLiabilityQuestion → Plan Effect
  | .ca7051x1 x => directSalesRows "7051.1" x
  | .ca7051x2 x => retailerSubstituteRows "7051.2" x
  | .ca7051x5 x => groceryMethodRows "7051.5" x

abbrev assumedRetailLiabilityRule := readPlan assumedRetailLiabilityPlan
theorem assumedRetailLiability_cases (key : String) (x : AssumedRetailLiabilityQuestion) (v : Judgments Effect) :
    resolve (assumedRetailLiabilityRule key) x = some v ↔ permits (assumedRetailLiabilityRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
