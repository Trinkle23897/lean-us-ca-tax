import TaxLaw.SpouseClaimLimitations
import TaxLaw.UnremittedWages
import TaxLaw.SuccessfulPartyAndBuyers
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive TradingSpouseQuestion where
  | ca11408x5 (facts : MaritalTaxIssue)
  | ca30285 (facts : MaritalTaxIssue)
  | ca32258 (facts : MaritalTaxIssue)
  | ca38454x5 (facts : MaritalTaxIssue)
  | ca40105 (facts : MaritalTaxIssue)
  | ca41099 (facts : MaritalTaxIssue)
  | ca43159x1 (facts : MaritalTaxIssue)
  | ca43159x2 (facts : MaritalTaxIssue)
  | ca45158 (facts : MaritalTaxIssue)
  | ca46159 (facts : MaritalTaxIssue)
  | ca50112x6 (facts : MaritalTaxIssue)
  | ca55045x1 (facts : MaritalTaxIssue)
  | ca60210x5 (facts : MaritalTaxIssue)
  | ca6456 (facts : MaritalTaxIssue)
  | ca7657x5 (facts : MaritalTaxIssue)
  | ca8880 (facts : MaritalTaxIssue)
  deriving Repr, ToJson, FromJson

def tradingSpousePlan : TradingSpouseQuestion → Plan Effect
  | .ca11408x5 x => tradingSpouseRows "11408.5" x
  | .ca30285 x => tradingSpouseRows "30285" x
  | .ca32258 x => tradingSpouseRows "32258" x
  | .ca38454x5 x => tradingSpouseRows "38454.5" x
  | .ca40105 x => tradingSpouseRows "40105" x
  | .ca41099 x => tradingSpouseRows "41099" x
  | .ca43159x1 x => tradingSpouseRows "43159.1" x
  | .ca43159x2 x => tradingSpouseRows "43159.2" x
  | .ca45158 x => tradingSpouseRows "45158" x
  | .ca46159 x => tradingSpouseRows "46159" x
  | .ca50112x6 x => tradingSpouseRows "50112.6" x
  | .ca55045x1 x => tradingSpouseRows "55045.1" x
  | .ca60210x5 x => tradingSpouseRows "60210.5" x
  | .ca6456 x => tradingSpouseRows "6456" x
  | .ca7657x5 x => tradingSpouseRows "7657.5" x
  | .ca8880 x => tradingSpouseRows "8880" x

abbrev tradingSpouseRule := readPlan tradingSpousePlan
theorem tradingSpouse_cases (key : String) (x : TradingSpouseQuestion) (v : Judgments Effect) :
    resolve (tradingSpouseRule key) x = some v ↔ permits (tradingSpouseRule key) x v :=
  prescribed_effect _ _ _

inductive UnremittedWageLeviesQuestion where
  | ca11453 (facts : WageDetermination)
  | ca30316 (facts : WageDetermination)
  | ca32387x5 (facts : WageDetermination)
  | ca38503x5 (facts : WageDetermination)
  | ca40156 (facts : WageDetermination)
  | ca41123x6 (facts : WageDetermination)
  | ca43444x3 (facts : WageDetermination)
  | ca45605x5 (facts : WageDetermination)
  | ca46407 (facts : WageDetermination)
  | ca50136x5 (facts : WageDetermination)
  | ca55205x5 (facts : WageDetermination)
  | ca60408 (facts : WageDetermination)
  | ca6704 (facts : WageDetermination)
  | ca8958 (facts : WageDetermination)
  deriving Repr, ToJson, FromJson

def unremittedWageLeviesPlan : UnremittedWageLeviesQuestion → Plan Effect
  | .ca11453 x => missedRemittanceRows "11453" "11452" x
  | .ca30316 x => missedRemittanceRows "30316" "30315" x
  | .ca32387x5 x => missedRemittanceRows "32387.5" "32387" x
  | .ca38503x5 x => missedRemittanceRows "38503.5" "38503" x
  | .ca40156 x => missedRemittanceRows "40156" "40155" x
  | .ca41123x6 x => missedRemittanceRows "41123.6" "41123.5" x
  | .ca43444x3 x => missedRemittanceRows "43444.3" "43444.2" x
  | .ca45605x5 x => missedRemittanceRows "45605.5" "45605" x
  | .ca46407 x => missedRemittanceRows "46407" "46406" x
  | .ca50136x5 x => missedRemittanceRows "50136.5" "50136" x
  | .ca55205x5 x => missedRemittanceRows "55205.5" "55205" x
  | .ca60408 x => missedRemittanceRows "60408" "60407" x
  | .ca6704 x => missedRemittanceRows "6704" "6703" x
  | .ca8958 x => missedRemittanceRows "8958" "8957" x

abbrev unremittedWageLeviesRule := readPlan unremittedWageLeviesPlan
theorem unremittedWageLevies_cases (key : String) (x : UnremittedWageLeviesQuestion) (v : Judgments Effect) :
    resolve (unremittedWageLeviesRule key) x = some v ↔ permits (unremittedWageLeviesRule key) x v :=
  prescribed_effect _ _ _

inductive PurchaserClearanceClockQuestion where
  | ca46452 (facts : TaxLaw.Merchants.Succession)
  | ca60472 (facts : TaxLaw.Merchants.Succession)
  | ca6812 (facts : TaxLaw.Merchants.Succession)
  | ca9022 (facts : TaxLaw.Merchants.Succession)
  deriving Repr, ToJson, FromJson

def purchaserClearanceClockPlan : PurchaserClearanceClockQuestion → Plan Effect
  | .ca46452 x => successorClockRows "46452" false x
  | .ca60472 x => successorClockRows "60472" true x
  | .ca6812 x => successorClockRows "6812" false x
  | .ca9022 x => successorClockRows "9022" false x

abbrev purchaserClearanceClockRule := readPlan purchaserClearanceClockPlan
theorem purchaserClearanceClock_cases (key : String) (x : PurchaserClearanceClockQuestion) (v : Judgments Effect) :
    resolve (purchaserClearanceClockRule key) x = some v ↔ permits (purchaserClearanceClockRule key) x v :=
  prescribed_effect _ _ _

inductive RefundPartyConditionsQuestion where
  | ca13108 (facts : RecoveryParty)
  | ca43478 (facts : RecoveryParty)
  | ca45708 (facts : RecoveryParty)
  | ca46528 (facts : RecoveryParty)
  | ca50149 (facts : RecoveryParty)
  | ca55248 (facts : RecoveryParty)
  deriving Repr, ToJson, FromJson

def refundPartyConditionsPlan : RefundPartyConditionsQuestion → Plan Effect
  | .ca13108 x => plaintiffBarRows "13108" x
  | .ca43478 x => plaintiffBarRows "43478" x
  | .ca45708 x => plaintiffBarRows "45708" x
  | .ca46528 x => plaintiffBarRows "46528" x
  | .ca50149 x => plaintiffBarRows "50149" x
  | .ca55248 x => plaintiffBarRows "55248" x

abbrev refundPartyConditionsRule := readPlan refundPartyConditionsPlan
theorem refundPartyConditions_cases (key : String) (x : RefundPartyConditionsQuestion) (v : Judgments Effect) :
    resolve (refundPartyConditionsRule key) x = some v ↔ permits (refundPartyConditionsRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
