import TaxLaw.CompromisedDebtTerms
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive CompromisedLiabilitiesQuestion where
  | ca19443 (facts : CompromiseRecord)
  | ca30459x15v202247435 (facts : CompromiseRecord)
  | ca30459x15v202247436 (facts : CompromiseRecord)
  | ca32471x5v202247438 (facts : CompromiseRecord)
  | ca32471x5v202247439 (facts : CompromiseRecord)
  | ca38800 (facts : CompromiseRecord)
  | ca40211x5 (facts : CompromiseRecord)
  | ca41171x5v202247464 (facts : CompromiseRecord)
  | ca41171x5v202247465 (facts : CompromiseRecord)
  | ca43522x5 (facts : CompromiseRecord)
  | ca45867x5 (facts : CompromiseRecord)
  | ca46628v202247488 (facts : CompromiseRecord)
  | ca46628v202247489 (facts : CompromiseRecord)
  | ca50156x18v202247497 (facts : CompromiseRecord)
  | ca50156x18v202247498 (facts : CompromiseRecord)
  | ca55332x5v2022474107 (facts : CompromiseRecord)
  | ca55332x5v2022474108 (facts : CompromiseRecord)
  | ca60637v2022474117 (facts : CompromiseRecord)
  | ca60637v2022474118 (facts : CompromiseRecord)
  | ca7093x6v202247410 (facts : CompromiseRecord)
  | ca7093x6v202247411 (facts : CompromiseRecord)
  | ca9278v202247425 (facts : CompromiseRecord)
  | ca9278v202247426 (facts : CompromiseRecord)
  deriving Repr, ToJson, FromJson

def compromisedLiabilitiesPlan : CompromisedLiabilitiesQuestion → Plan Effect
  | .ca19443 x => compromiseRows "19443" .income .standing "" x
  | .ca30459x15v202247435 x => compromiseRows "CA:30459.15@RTC30459.15.202247435" (.excise (.program .tobacco)) .until2028 "30455" x
  | .ca30459x15v202247436 x => compromiseRows "CA:30459.15@RTC30459.15.202247436" (.excise (.program .tobacco)) .from2028 "30455" x
  | .ca32471x5v202247438 x => compromiseRows "CA:32471.5@RTC32471.5.202247438" (.excise (.program .alcohol)) .until2028 "32455" x
  | .ca32471x5v202247439 x => compromiseRows "CA:32471.5@RTC32471.5.202247439" (.excise (.program .alcohol)) .from2028 "32455" x
  | .ca38800 x => compromiseRows "38800" (.excise .timber) .standing "38705" x
  | .ca40211x5 x => compromiseRows "40211.5" (.excise (.program .energy)) .standing "40175" x
  | .ca41171x5v202247464 x => compromiseRows "CA:41171.5@RTC41171.5.202247464" (.excise (.program .phone)) .until2028 "41132" x
  | .ca41171x5v202247465 x => compromiseRows "CA:41171.5@RTC41171.5.202247465" (.excise (.program .phone)) .from2028 "41132" x
  | .ca43522x5 x => compromiseRows "43522.5" (.excise (.program .hazard)) .standing "43651" x
  | .ca45867x5 x => compromiseRows "45867.5" (.excise (.program .waste)) .standing "45855" x
  | .ca46628v202247488 x => compromiseRows "CA:46628@RTC46628.202247488" (.excise (.program .oil)) .until2028 "46751" x
  | .ca46628v202247489 x => compromiseRows "CA:46628@RTC46628.202247489" (.excise (.program .oil)) .from2028 "40175" x
  | .ca50156x18v202247497 x => compromiseRows "CA:50156.18@RTC50156.18.202247497" (.excise (.program .tank)) .until2028 "50159" x
  | .ca50156x18v202247498 x => compromiseRows "CA:50156.18@RTC50156.18.202247498" (.excise (.program .tank)) .from2028 "50159" x
  | .ca55332x5v2022474107 x => compromiseRows "CA:55332.5@RTC55332.5.2022474107" (.excise (.program .feeCollect)) .until2028 "55381" x
  | .ca55332x5v2022474108 x => compromiseRows "CA:55332.5@RTC55332.5.2022474108" (.excise (.program .feeCollect)) .from2028 "55381" x
  | .ca60637v2022474117 x => compromiseRows "CA:60637@RTC60637.2022474117" (.excise (.program .diesel)) .until2028 "60609" x
  | .ca60637v2022474118 x => compromiseRows "CA:60637@RTC60637.2022474118" (.excise (.program .diesel)) .from2028 "60609" x
  | .ca7093x6v202247410 x => compromiseRows "CA:7093.6@RTC7093.6.202247410" .sales .until2028 "7056" x
  | .ca7093x6v202247411 x => compromiseRows "CA:7093.6@RTC7093.6.202247411" .sales .from2028 "7056" x
  | .ca9278v202247425 x => compromiseRows "CA:9278@RTC9278.202247425" (.excise (.program .useFuel)) .until2028 "9255" x
  | .ca9278v202247426 x => compromiseRows "CA:9278@RTC9278.202247426" (.excise (.program .useFuel)) .from2028 "9255" x

abbrev compromisedLiabilitiesRule := readPlan compromisedLiabilitiesPlan
theorem compromisedLiabilities_cases (key : String) (x : CompromisedLiabilitiesQuestion) (v : Judgments Effect) :
    resolve (compromisedLiabilitiesRule key) x = some v ↔ permits (compromisedLiabilitiesRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
