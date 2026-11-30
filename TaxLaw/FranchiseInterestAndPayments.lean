import TaxLaw.FranchisePaymentHistory
import TaxLaw.AdjustedFranchiseRates
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive FranchiseAdjustedRateQuestion where
  | ca19521 (facts : InterestDay)
  deriving Repr, ToJson, FromJson

def franchiseAdjustedRatePlan : FranchiseAdjustedRateQuestion → Plan Effect
  | .ca19521 x => adjustedRateRows "19521" x

abbrev franchiseAdjustedRateRule := readPlan franchiseAdjustedRatePlan
theorem franchiseAdjustedRate_cases (key : String) (x : FranchiseAdjustedRateQuestion) (v : Judgments Effect) :
    resolve (franchiseAdjustedRateRule key) x = some v ↔ permits (franchiseAdjustedRateRule key) x v :=
  prescribed_effect _ _ _

inductive FranchiseRemittanceHistoryQuestion where
  | ca19011 (facts : FranchiseRemittance)
  | ca19011x5 (facts : FranchiseRemittance)
  deriving Repr, ToJson, FromJson

def franchiseRemittanceHistoryPlan : FranchiseRemittanceHistoryQuestion → Plan Effect
  | .ca19011 x => paymentHistoryRows "19011" false x
  | .ca19011x5 x => paymentHistoryRows "19011.5" true x

abbrev franchiseRemittanceHistoryRule := readPlan franchiseRemittanceHistoryPlan
theorem franchiseRemittanceHistory_cases (key : String) (x : FranchiseRemittanceHistoryQuestion) (v : Judgments Effect) :
    resolve (franchiseRemittanceHistoryRule key) x = some v ↔ permits (franchiseRemittanceHistoryRule key) x v :=
  prescribed_effect _ _ _

inductive ExciseRemittanceRouteQuestion where
  | ca30192 (facts : BankOrder)
  | ca40069 (facts : BankOrder)
  | ca43172 (facts : BankOrder)
  | ca60252 (facts : BankOrder)
  | ca8762 (facts : BankOrder)
  | ca45162 (facts : BankOrder)
  | ca46162 (facts : BankOrder)
  | ca50112x9 (facts : BankOrder)
  | ca55052 (facts : BankOrder)
  | ca32262 (facts : BankOrder)
  | ca41062 (facts : BankOrder)
  | ca7659x92 (facts : BankOrder)
  deriving Repr, ToJson, FromJson

def exciseRemittanceRoutePlan : ExciseRemittanceRouteQuestion → Plan Effect
  | .ca30192 x => routeRows "30192" "30190" x
  | .ca40069 x => routeRows "40069" "40067" x
  | .ca43172 x => routeRows "43172" "43170" x
  | .ca60252 x => routeRows "60252" "60250" x
  | .ca8762 x => routeRows "8762" "8760" x
  | .ca45162 x => routeRows "45162" "45160" x
  | .ca46162 x => routeRows "46162" "46160" x
  | .ca50112x9 x => routeRows "50112.9" "50112.7" x
  | .ca55052 x => routeRows "55052" "55050" x
  | .ca32262 x => routeRows "32262" "32260" x
  | .ca41062 x => routeRows "41062" "41060" x
  | .ca7659x92 x => routeRows "7659.92" "7659.9" x

abbrev exciseRemittanceRouteRule := readPlan exciseRemittanceRoutePlan
theorem exciseRemittanceRoute_cases (key : String) (x : ExciseRemittanceRouteQuestion) (v : Judgments Effect) :
    resolve (exciseRemittanceRouteRule key) x = some v ↔ permits (exciseRemittanceRouteRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
