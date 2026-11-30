import TaxLaw.FuelRefundInterest
import TaxLaw.DeficiencyOffsets
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive AssessedBalancesQuestion where
  | ca30202 (facts : AssessedBalance)
  | ca30223 (facts : AssessedBalance)
  | ca38412 (facts : AssessedBalance)
  | ca38423 (facts : AssessedBalance)
  | ca40072 (facts : AssessedBalance)
  | ca40083 (facts : AssessedBalance)
  | ca41071 (facts : AssessedBalance)
  | ca41082 (facts : AssessedBalance)
  | ca46253 (facts : AssessedBalance)
  | ca60302 (facts : AssessedBalance)
  | ca60314 (facts : AssessedBalance)
  | ca7661 (facts : AssessedBalance)
  | ca7674 (facts : AssessedBalance)
  | ca8777 (facts : AssessedBalance)
  | ca8803 (facts : AssessedBalance)
  | ca6482 (facts : AssessedBalance)
  | ca6513 (facts : AssessedBalance)
  deriving Repr, ToJson, FromJson

def assessedBalancesPlan : AssessedBalancesQuestion → Plan Effect
  | .ca30202 x => exciseBalanceRows "30202" x
  | .ca30223 x => exciseBalanceRows "30223" x
  | .ca38412 x => exciseBalanceRows "38412" x
  | .ca38423 x => exciseBalanceRows "38423" x
  | .ca40072 x => exciseBalanceRows "40072" x
  | .ca40083 x => exciseBalanceRows "40083" x
  | .ca41071 x => exciseBalanceRows "41071" x
  | .ca41082 x => exciseBalanceRows "41082" x
  | .ca46253 x => exciseBalanceRows "46253" x
  | .ca60302 x => exciseBalanceRows "60302" x
  | .ca60314 x => exciseBalanceRows "60314" x
  | .ca7661 x => exciseBalanceRows "7661" x
  | .ca7674 x => exciseBalanceRows "7674" x
  | .ca8777 x => exciseBalanceRows "8777" x
  | .ca8803 x => exciseBalanceRows "8803" x
  | .ca6482 x => exciseBalanceRows "6482" x
  | .ca6513 x => exciseBalanceRows "6513" x

abbrev assessedBalancesRule := readPlan assessedBalancesPlan
theorem assessedBalances_cases (key : String) (x : AssessedBalancesQuestion) (v : Judgments Effect) :
    resolve (assessedBalancesRule key) x = some v ↔ permits (assessedBalancesRule key) x v :=
  prescribed_effect _ _ _

inductive OverpaymentInterestDatesQuestion where
  | ca30179 (facts : InterestOnExcess)
  | ca30366 (facts : InterestOnExcess)
  | ca32405 (facts : InterestOnExcess)
  | ca38606 (facts : InterestOnExcess)
  | ca40116 (facts : InterestOnExcess)
  | ca41105 (facts : InterestOnExcess)
  | ca43455 (facts : InterestOnExcess)
  | ca45655 (facts : InterestOnExcess)
  | ca46506 (facts : InterestOnExcess)
  | ca50142x1 (facts : InterestOnExcess)
  | ca55225 (facts : InterestOnExcess)
  | ca60524 (facts : InterestOnExcess)
  | ca6907 (facts : InterestOnExcess)
  | ca8130 (facts : InterestOnExcess)
  | ca9155 (facts : InterestOnExcess)
  deriving Repr, ToJson, FromJson

def overpaymentInterestDatesPlan : OverpaymentInterestDatesQuestion → Plan Effect
  | .ca30179 x => interestOnOverpaymentRows "30179" x
  | .ca30366 x => interestOnOverpaymentRows "30366" x
  | .ca32405 x => interestOnOverpaymentRows "32405" x
  | .ca38606 x => interestOnOverpaymentRows "38606" x
  | .ca40116 x => interestOnOverpaymentRows "40116" x
  | .ca41105 x => interestOnOverpaymentRows "41105" x
  | .ca43455 x => interestOnOverpaymentRows "43455" x
  | .ca45655 x => interestOnOverpaymentRows "45655" x
  | .ca46506 x => interestOnOverpaymentRows "46506" x
  | .ca50142x1 x => interestOnOverpaymentRows "50142.1" x
  | .ca55225 x => interestOnOverpaymentRows "55225" x
  | .ca60524 x => interestOnOverpaymentRows "60524" x
  | .ca6907 x => interestOnOverpaymentRows "6907" x
  | .ca8130 x => interestOnOverpaymentRows "8130" x
  | .ca9155 x => interestOnOverpaymentRows "9155" x

abbrev overpaymentInterestDatesRule := readPlan overpaymentInterestDatesPlan
theorem overpaymentInterestDates_cases (key : String) (x : OverpaymentInterestDatesQuestion) (v : Judgments Effect) :
    resolve (overpaymentInterestDatesRule key) x = some v ↔ permits (overpaymentInterestDatesRule key) x v :=
  prescribed_effect _ _ _

inductive IntentionallyOverpaidQuestion where
  | ca6908 (facts : VoluntaryDelay)
  deriving Repr, ToJson, FromJson

def intentionallyOverpaidPlan : IntentionallyOverpaidQuestion → Plan Effect
  | .ca6908 x => delayRows "6908" x

abbrev intentionallyOverpaidRule := readPlan intentionallyOverpaidPlan
theorem intentionallyOverpaid_cases (key : String) (x : IntentionallyOverpaidQuestion) (v : Judgments Effect) :
    resolve (intentionallyOverpaidRule key) x = some v ↔ permits (intentionallyOverpaidRule key) x v :=
  prescribed_effect _ _ _

inductive ExportNoInterestQuestion where
  | ca30179x1 (facts : ExportedTobaccoClaim)
  deriving Repr, ToJson, FromJson

def exportNoInterestPlan : ExportNoInterestQuestion → Plan Effect
  | .ca30179x1 x => promptExportRows "30179.1" x

abbrev exportNoInterestRule := readPlan exportNoInterestPlan
theorem exportNoInterest_cases (key : String) (x : ExportNoInterestQuestion) (v : Judgments Effect) :
    resolve (exportNoInterestRule key) x = some v ↔ permits (exportNoInterestRule key) x v :=
  prescribed_effect _ _ _

inductive FuelClaimInterestQuestion where
  | ca60511 (facts : FuelClaimTimes)
  | ca8108 (facts : FuelClaimTimes)
  deriving Repr, ToJson, FromJson

def fuelClaimInterestPlan : FuelClaimInterestQuestion → Plan Effect
  | .ca60511 x => fuelRefundRows "60511" x
  | .ca8108 x => fuelRefundRows "8108" x

abbrev fuelClaimInterestRule := readPlan fuelClaimInterestPlan
theorem fuelClaimInterest_cases (key : String) (x : FuelClaimInterestQuestion) (v : Judgments Effect) :
    resolve (fuelClaimInterestRule key) x = some v ↔ permits (fuelClaimInterestRule key) x v :=
  prescribed_effect _ _ _

inductive RailExcessInterestQuestion where
  | ca11555 (facts : PrivateCarOverpayment)
  deriving Repr, ToJson, FromJson

def railExcessInterestPlan : RailExcessInterestQuestion → Plan Effect
  | .ca11555 x => railRefundRows "11555" x

abbrev railExcessInterestRule := readPlan railExcessInterestPlan
theorem railExcessInterest_cases (key : String) (x : RailExcessInterestQuestion) (v : Judgments Effect) :
    resolve (railExcessInterestRule key) x = some v ↔ permits (railExcessInterestRule key) x v :=
  prescribed_effect _ _ _

inductive PeriodLiabilityOffsetsQuestion where
  | ca30203 (facts : CrossPeriodBalance)
  | ca30222 (facts : CrossPeriodBalance)
  | ca38413 (facts : CrossPeriodBalance)
  | ca38422 (facts : CrossPeriodBalance)
  | ca40073 (facts : CrossPeriodBalance)
  | ca40082 (facts : CrossPeriodBalance)
  | ca41072 (facts : CrossPeriodBalance)
  | ca41081 (facts : CrossPeriodBalance)
  | ca46252 (facts : CrossPeriodBalance)
  | ca60356 (facts : CrossPeriodBalance)
  | ca7714 (facts : CrossPeriodBalance)
  | ca8778 (facts : CrossPeriodBalance)
  | ca8802 (facts : CrossPeriodBalance)
  | ca6483 (facts : CrossPeriodBalance)
  | ca6512 (facts : CrossPeriodBalance)
  deriving Repr, ToJson, FromJson

def periodLiabilityOffsetsPlan : PeriodLiabilityOffsetsQuestion → Plan Effect
  | .ca30203 x => deficiencyOffsetRows "30203" x
  | .ca30222 x => deficiencyOffsetRows "30222" x
  | .ca38413 x => deficiencyOffsetRows "38413" x
  | .ca38422 x => deficiencyOffsetRows "38422" x
  | .ca40073 x => deficiencyOffsetRows "40073" x
  | .ca40082 x => deficiencyOffsetRows "40082" x
  | .ca41072 x => deficiencyOffsetRows "41072" x
  | .ca41081 x => deficiencyOffsetRows "41081" x
  | .ca46252 x => deficiencyOffsetRows "46252" x
  | .ca60356 x => deficiencyOffsetRows "60356" x
  | .ca7714 x => deficiencyOffsetRows "7714" x
  | .ca8778 x => deficiencyOffsetRows "8778" x
  | .ca8802 x => deficiencyOffsetRows "8802" x
  | .ca6483 x => deficiencyOffsetRows "6483" x
  | .ca6512 x => deficiencyOffsetRows "6512" x

abbrev periodLiabilityOffsetsRule := readPlan periodLiabilityOffsetsPlan
theorem periodLiabilityOffsets_cases (key : String) (x : PeriodLiabilityOffsetsQuestion) (v : Judgments Effect) :
    resolve (periodLiabilityOffsetsRule key) x = some v ↔ permits (periodLiabilityOffsetsRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
