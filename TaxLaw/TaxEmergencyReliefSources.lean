import TaxLaw.ExcisePeriodExtensions
import TaxLaw.DailyExciseAdjustment
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive CalamityReliefQuestion where
  | ca30282 (facts : AssessedCharge)
  | ca32255 (facts : AssessedCharge)
  | ca38452 (facts : AssessedCharge)
  | ca40102 (facts : AssessedCharge)
  | ca41096 (facts : AssessedCharge)
  | ca43157 (facts : AssessedCharge)
  | ca45155 (facts : AssessedCharge)
  | ca46156 (facts : AssessedCharge)
  | ca50112x2 (facts : AssessedCharge)
  | ca55044 (facts : AssessedCharge)
  | ca60209 (facts : AssessedCharge)
  | ca7657 (facts : AssessedCharge)
  | ca8877 (facts : AssessedCharge)
  | ca30283 (facts : AssessedCharge)
  | ca32256 (facts : AssessedCharge)
  | ca38453 (facts : AssessedCharge)
  | ca40103 (facts : AssessedCharge)
  | ca41097 (facts : AssessedCharge)
  | ca43158 (facts : AssessedCharge)
  | ca45156 (facts : AssessedCharge)
  | ca46157 (facts : AssessedCharge)
  | ca50112x3 (facts : AssessedCharge)
  | ca55046x5 (facts : AssessedCharge)
  | ca60211 (facts : AssessedCharge)
  | ca7658 (facts : AssessedCharge)
  | ca8878 (facts : AssessedCharge)
  | ca6593 (facts : AssessedCharge)
  deriving Repr, ToJson, FromJson

def calamityReliefPlan : CalamityReliefQuestion → Plan Effect
  | .ca30282 x => exciseReliefRows "30282" false ["30171", "30190", "30221", "30264", "30281"] [.report,.payment] x
  | .ca32255 x => exciseReliefRows "32255" false ["32252", "32260", "32291", "32305"] [.taxReturn,.payment] x
  | .ca38452 x => exciseReliefRows "38452" false ["38421", "38451"] [.taxReturn,.payment] x
  | .ca40102 x => exciseReliefRows "40102" false ["40067", "40081", "40096", "40101"] [.taxReturn,.payment] x
  | .ca41096 x => exciseReliefRows "41096" false ["41060", "41080", "41090", "41095"] [.taxReturn,.payment] x
  | .ca43157 x => exciseReliefRows "43157" false ["43155", "43155.01", "43170", "43306"] [.taxReturn,.installment,.prepayment,.payment] x
  | .ca45155 x => exciseReliefRows "45155" false ["45153", "45160", "45306"] [.report,.taxReturn,.payment] x
  | .ca46156 x => exciseReliefRows "46156" false ["46154", "46154.1", "46160", "46251", "46356"] [.taxReturn,.payment] x
  | .ca50112x2 x => exciseReliefRows "50112.2" false ["50112", "50112.7", "50119"] [.report,.payment] x
  | .ca55044 x => exciseReliefRows "55044" false ["34013", "55042", "55050", "55086"] [.taxReturn,.payment] x
  | .ca60209 x => exciseReliefRows "60209" false ["60207", "60250", "60301", "60338", "60355"] [.report,.taxReturn,.payment] x
  | .ca7657 x => exciseReliefRows "7657" false ["7655", "7659.5", "7659.6", "7659.9", "7660", "7705", "7713"] [.report,.taxReturn,.payment] x
  | .ca8877 x => exciseReliefRows "8877" false ["8760", "8801", "8854", "8876"] [.taxReturn,.payment] x
  | .ca30283 x => exciseReliefRows "30283" true ["30171", "30185", "30190", "30223", "30281"] [.taxReturn,.payment] x
  | .ca32256 x => exciseReliefRows "32256" true ["32252", "32253", "32260", "32291"] [.report,.payment] x
  | .ca38453 x => exciseReliefRows "38453" true ["38405", "38423", "38451"] [.taxReturn,.payment] x
  | .ca40103 x => exciseReliefRows "40103" true ["40065", "40067", "40083", "40101"] [.report,.payment] x
  | .ca41097 x => exciseReliefRows "41097" true ["41054", "41060", "41082", "41095"] [.taxReturn,.payment] x
  | .ca43158 x => exciseReliefRows "43158" true ["43154", "43155", "43155.01", "43170", "43201", "43201.01"] [.taxReturn,.payment] x
  | .ca45156 x => exciseReliefRows "45156" true ["45152", "45153", "45160", "45201"] [.taxReturn,.payment] x
  | .ca46157 x => exciseReliefRows "46157" true ["46153", "46154", "46160", "46253"] [.taxReturn,.payment] x
  | .ca50112x3 x => exciseReliefRows "50112.3" true ["50111", "50112", "50112.7"] [.report,.payment] x
  | .ca55046x5 x => exciseReliefRows "55046.5" true ["55041", "55042", "55050", "55061"] [.taxReturn,.payment] x
  | .ca60211 x => exciseReliefRows "60211" true ["60207", "60208", "60250", "60302", "60339"] [.taxReturn,.payment] x
  | .ca7658 x => exciseReliefRows "7658" true ["7655", "7656", "7659.9", "7661", "7706"] [.taxReturn,.payment] x
  | .ca8878 x => exciseReliefRows "8878" true ["8754", "8760", "8803", "8876"] [.taxReturn,.payment] x
  | .ca6593 x => exciseReliefRows "6593" true ["6459", "6480.4", "6480.8", "6513", "6591", "6592.5"] [.taxReturn,.payment] x

abbrev calamityReliefRule := readPlan calamityReliefPlan
theorem calamityRelief_cases (key : String) (x : CalamityReliefQuestion) (v : Judgments Effect) :
    resolve (calamityReliefRule key) x = some v ↔ permits (calamityReliefRule key) x v :=
  prescribed_effect _ _ _

inductive SalesPenaltyReliefQuestion where
  | ca6592 (facts : SalesCause)
  deriving Repr, ToJson, FromJson

def salesPenaltyReliefPlan : SalesPenaltyReliefQuestion → Plan Effect
  | .ca6592 x => salesCauseRows "6592" ["6452.05", "6476", "6477", "6479.3", "6480.4", "6511", "6565", "6591", "7051.2", "7073", "7074"] x

abbrev salesPenaltyReliefRule := readPlan salesPenaltyReliefPlan
theorem salesPenaltyRelief_cases (key : String) (x : SalesPenaltyReliefQuestion) (v : Judgments Effect) :
    resolve (salesPenaltyReliefRule key) x = some v ↔ permits (salesPenaltyReliefRule key) x v :=
  prescribed_effect _ _ _

inductive ModifiedRateInterestQuestion where
  | ca6591x5 (facts : ModifiedPeriod)
  deriving Repr, ToJson, FromJson

def modifiedRateInterestPlan : ModifiedRateInterestQuestion → Plan Effect
  | .ca6591x5 x => modifiedRateRows "6591.5" x

abbrev modifiedRateInterestRule := readPlan modifiedRateInterestPlan
theorem modifiedRateInterest_cases (key : String) (x : ModifiedRateInterestQuestion) (v : Judgments Effect) :
    resolve (modifiedRateInterestRule key) x = some v ↔ permits (modifiedRateInterestRule key) x v :=
  prescribed_effect _ _ _

inductive DailyInterestAdjustmentQuestion where
  | ca30281x5 (facts : AdjustmentRequest)
  | ca32252x5 (facts : AdjustmentRequest)
  | ca38451x5 (facts : AdjustmentRequest)
  | ca40101x5 (facts : AdjustmentRequest)
  | ca41095x5 (facts : AdjustmentRequest)
  | ca43155x5 (facts : AdjustmentRequest)
  | ca45153x5 (facts : AdjustmentRequest)
  | ca46154x5 (facts : AdjustmentRequest)
  | ca50112x1 (facts : AdjustmentRequest)
  | ca55042x5 (facts : AdjustmentRequest)
  | ca60207x5 (facts : AdjustmentRequest)
  | ca7655x5 (facts : AdjustmentRequest)
  | ca8876x5 (facts : AdjustmentRequest)
  | ca6591x6 (facts : AdjustmentRequest)
  deriving Repr, ToJson, FromJson

def dailyInterestAdjustmentPlan : DailyInterestAdjustmentQuestion → Plan Effect
  | .ca30281x5 x => dailyAdjustmentRows "30281.5" (.excise .tobacco) x
  | .ca32252x5 x => dailyAdjustmentRows "32252.5" (.excise .alcohol) x
  | .ca38451x5 x => dailyAdjustmentRows "38451.5" (.excise .timber) x
  | .ca40101x5 x => dailyAdjustmentRows "40101.5" (.excise .energy) x
  | .ca41095x5 x => dailyAdjustmentRows "41095.5" (.excise .phone) x
  | .ca43155x5 x => dailyAdjustmentRows "43155.5" (.excise .hazard) x
  | .ca45153x5 x => dailyAdjustmentRows "45153.5" (.excise .waste) x
  | .ca46154x5 x => dailyAdjustmentRows "46154.5" (.excise .oil) x
  | .ca50112x1 x => dailyAdjustmentRows "50112.1" (.excise .tank) x
  | .ca55042x5 x => dailyAdjustmentRows "55042.5" (.excise .feeCollect) x
  | .ca60207x5 x => dailyAdjustmentRows "60207.5" (.excise .diesel) x
  | .ca7655x5 x => dailyAdjustmentRows "7655.5" (.excise .motor) x
  | .ca8876x5 x => dailyAdjustmentRows "8876.5" (.excise .useFuel) x
  | .ca6591x6 x => dailyAdjustmentRows "6591.6" .sales x

abbrev dailyInterestAdjustmentRule := readPlan dailyInterestAdjustmentPlan
theorem dailyInterestAdjustment_cases (key : String) (x : DailyInterestAdjustmentQuestion) (v : Judgments Effect) :
    resolve (dailyInterestAdjustmentRule key) x = some v ↔ permits (dailyInterestAdjustmentRule key) x v :=
  prescribed_effect _ _ _

inductive ExciseDisasterExtensionQuestion where
  | ca30185 (facts : PeriodExtension)
  | ca32253 (facts : PeriodExtension)
  | ca38405 (facts : PeriodExtension)
  | ca40065 (facts : PeriodExtension)
  | ca41054 (facts : PeriodExtension)
  | ca43154 (facts : PeriodExtension)
  | ca45152 (facts : PeriodExtension)
  | ca46153 (facts : PeriodExtension)
  | ca55041 (facts : PeriodExtension)
  | ca60208 (facts : PeriodExtension)
  | ca7656 (facts : PeriodExtension)
  | ca8754 (facts : PeriodExtension)
  | ca50111 (facts : PeriodExtension)
  | ca30172 (facts : PeriodExtension)
  deriving Repr, ToJson, FromJson

def exciseDisasterExtensionPlan : ExciseDisasterExtensionQuestion → Plan Effect
  | .ca30185 x => extensionScopeRows "30185" [.report,.taxReturn,.payment] x
  | .ca32253 x => extensionScopeRows "32253" [.report,.payment] x
  | .ca38405 x => extensionScopeRows "38405" [.taxReturn,.payment] x
  | .ca40065 x => extensionScopeRows "40065" [.taxReturn,.payment] x
  | .ca41054 x => extensionScopeRows "41054" [.taxReturn,.payment] x
  | .ca43154 x => extensionScopeRows "43154" [.taxReturn,.payment] x
  | .ca45152 x => extensionScopeRows "45152" [.report,.taxReturn,.payment] x
  | .ca46153 x => extensionScopeRows "46153" [.taxReturn,.payment] x
  | .ca55041 x => extensionScopeRows "55041" [.taxReturn,.payment] x
  | .ca60208 x => extensionScopeRows "60208" [.report,.taxReturn,.payment] x
  | .ca7656 x => extensionScopeRows "7656" [.report,.taxReturn,.payment] x
  | .ca8754 x => extensionScopeRows "8754" [.taxReturn,.payment] x
  | .ca50111 x => extensionScopeRows "50111" [.report,.payment] x
  | .ca30172 x => stampRows "30172" x

abbrev exciseDisasterExtensionRule := readPlan exciseDisasterExtensionPlan
theorem exciseDisasterExtension_cases (key : String) (x : ExciseDisasterExtensionQuestion) (v : Judgments Effect) :
    resolve (exciseDisasterExtensionRule key) x = some v ↔ permits (exciseDisasterExtensionRule key) x v :=
  prescribed_effect _ _ _

inductive SalesBudgetExtensionQuestion where
  | ca6459 (facts : BudgetExtension)
  | ca6459x5 (facts : Procedure.Emergency)
  deriving Repr, ToJson, FromJson

def salesBudgetExtensionPlan : SalesBudgetExtensionQuestion → Plan Effect
  | .ca6459 x => budgetExtensionRows "6459" x
  | .ca6459x5 x => extensionRows "6459.5" "tax" x

abbrev salesBudgetExtensionRule := readPlan salesBudgetExtensionPlan
theorem salesBudgetExtension_cases (key : String) (x : SalesBudgetExtensionQuestion) (v : Judgments Effect) :
    resolve (salesBudgetExtensionRule key) x = some v ↔ permits (salesBudgetExtensionRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
