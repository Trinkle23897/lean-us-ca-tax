import TaxLaw.LevyOnRecurringPayments
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive RestrainedAccountsQuestion where
  | ca30311 (facts : RestrainedTransfer)
  | ca30312 (facts : RestrainedTransfer)
  | ca30313 (facts : RestrainedTransfer)
  | ca30314 (facts : RestrainedTransfer)
  | ca32381 (facts : RestrainedTransfer)
  | ca32382 (facts : RestrainedTransfer)
  | ca32383 (facts : RestrainedTransfer)
  | ca32384 (facts : RestrainedTransfer)
  | ca40151 (facts : RestrainedTransfer)
  | ca40152 (facts : RestrainedTransfer)
  | ca40153 (facts : RestrainedTransfer)
  | ca40154 (facts : RestrainedTransfer)
  | ca41120 (facts : RestrainedTransfer)
  | ca41121 (facts : RestrainedTransfer)
  | ca41122 (facts : RestrainedTransfer)
  | ca41123 (facts : RestrainedTransfer)
  | ca43441 (facts : RestrainedTransfer)
  | ca43442 (facts : RestrainedTransfer)
  | ca43443 (facts : RestrainedTransfer)
  | ca43444 (facts : RestrainedTransfer)
  | ca45601 (facts : RestrainedTransfer)
  | ca45602 (facts : RestrainedTransfer)
  | ca45603 (facts : RestrainedTransfer)
  | ca45604 (facts : RestrainedTransfer)
  | ca46402 (facts : RestrainedTransfer)
  | ca46403 (facts : RestrainedTransfer)
  | ca46404 (facts : RestrainedTransfer)
  | ca46405 (facts : RestrainedTransfer)
  | ca50132 (facts : RestrainedTransfer)
  | ca50133 (facts : RestrainedTransfer)
  | ca50134 (facts : RestrainedTransfer)
  | ca50135 (facts : RestrainedTransfer)
  | ca55201 (facts : RestrainedTransfer)
  | ca55202 (facts : RestrainedTransfer)
  | ca55203 (facts : RestrainedTransfer)
  | ca55204 (facts : RestrainedTransfer)
  | ca60402 (facts : RestrainedTransfer)
  | ca60403 (facts : RestrainedTransfer)
  | ca60404 (facts : RestrainedTransfer)
  | ca60405 (facts : RestrainedTransfer)
  | ca7851 (facts : RestrainedTransfer)
  | ca7852 (facts : RestrainedTransfer)
  | ca7853 (facts : RestrainedTransfer)
  | ca7854 (facts : RestrainedTransfer)
  | ca8952 (facts : RestrainedTransfer)
  | ca8953 (facts : RestrainedTransfer)
  | ca8954 (facts : RestrainedTransfer)
  | ca8955 (facts : RestrainedTransfer)
  | ca11451 (facts : RestrainedTransfer)
  | ca38502 (facts : RestrainedTransfer)
  | ca6702 (facts : RestrainedTransfer)
  deriving Repr, ToJson, FromJson

def restrainedAccountsPlan : RestrainedAccountsQuestion → Plan Effect
  | .ca30311 x => restraintRows "30311" "30311" .notify x
  | .ca30312 x => restraintRows "30312" "30311" .prevent x
  | .ca30313 x => restraintRows "30313" "30311" .report x
  | .ca30314 x => restraintRows "30314" "30311" .damages x
  | .ca32381 x => restraintRows "32381" "32381" .notify x
  | .ca32382 x => restraintRows "32382" "32381" .prevent x
  | .ca32383 x => restraintRows "32383" "32381" .report x
  | .ca32384 x => restraintRows "32384" "32381" .damages x
  | .ca40151 x => restraintRows "40151" "40151" .notify x
  | .ca40152 x => restraintRows "40152" "40151" .prevent x
  | .ca40153 x => restraintRows "40153" "40151" .report x
  | .ca40154 x => restraintRows "40154" "40151" .damages x
  | .ca41120 x => restraintRows "41120" "41120" .notify x
  | .ca41121 x => restraintRows "41121" "41120" .prevent x
  | .ca41122 x => restraintRows "41122" "41120" .report x
  | .ca41123 x => restraintRows "41123" "41120" .damages x
  | .ca43441 x => restraintRows "43441" "43441" .notify x
  | .ca43442 x => restraintRows "43442" "43441" .prevent x
  | .ca43443 x => restraintRows "43443" "43441" .report x
  | .ca43444 x => restraintRows "43444" "43441" .damages x
  | .ca45601 x => restraintRows "45601" "45601" .notify x
  | .ca45602 x => restraintRows "45602" "45601" .prevent x
  | .ca45603 x => restraintRows "45603" "45601" .report x
  | .ca45604 x => restraintRows "45604" "45601" .damages x
  | .ca46402 x => restraintRows "46402" "46402" .notify x
  | .ca46403 x => restraintRows "46403" "46402" .prevent x
  | .ca46404 x => restraintRows "46404" "46402" .report x
  | .ca46405 x => restraintRows "46405" "46402" .damages x
  | .ca50132 x => restraintRows "50132" "50132" .notify x
  | .ca50133 x => restraintRows "50133" "50132" .prevent x
  | .ca50134 x => restraintRows "50134" "50132" .report x
  | .ca50135 x => restraintRows "50135" "50132" .damages x
  | .ca55201 x => restraintRows "55201" "55201" .notify x
  | .ca55202 x => restraintRows "55202" "55201" .prevent x
  | .ca55203 x => restraintRows "55203" "55201" .report x
  | .ca55204 x => restraintRows "55204" "55201" .damages x
  | .ca60402 x => restraintRows "60402" "60402" .notify x
  | .ca60403 x => restraintRows "60403" "60402" .prevent x
  | .ca60404 x => restraintRows "60404" "60402" .report x
  | .ca60405 x => restraintRows "60405" "60402" .damages x
  | .ca7851 x => restraintRows "7851" "7851" .notify x
  | .ca7852 x => restraintRows "7852" "7851" .prevent x
  | .ca7853 x => restraintRows "7853" "7851" .report x
  | .ca7854 x => restraintRows "7854" "7851" .damages x
  | .ca8952 x => restraintRows "8952" "8952" .notify x
  | .ca8953 x => restraintRows "8953" "8952" .prevent x
  | .ca8954 x => restraintRows "8954" "8952" .report x
  | .ca8955 x => restraintRows "8955" "8952" .damages x
  | .ca11451 x => restraintRows "11451" "11451" .combined x
  | .ca38502 x => restraintRows "38502" "38502" .combined x
  | .ca6702 x => restraintRows "6702" "6702" .combined x

abbrev restrainedAccountsRule := readPlan restrainedAccountsPlan
theorem restrainedAccounts_cases (key : String) (x : RestrainedAccountsQuestion) (v : Judgments Effect) :
    resolve (restrainedAccountsRule key) x = some v ↔ permits (restrainedAccountsRule key) x v :=
  prescribed_effect _ _ _

inductive LeviesOnPaymentsQuestion where
  | ca30315 (facts : HolderLevy)
  | ca32387 (facts : HolderLevy)
  | ca40155 (facts : HolderLevy)
  | ca41123x5 (facts : HolderLevy)
  | ca43444x2 (facts : HolderLevy)
  | ca45605 (facts : HolderLevy)
  | ca46406 (facts : HolderLevy)
  | ca50136 (facts : HolderLevy)
  | ca55205 (facts : HolderLevy)
  | ca60407 (facts : HolderLevy)
  | ca7855 (facts : HolderLevy)
  | ca8957 (facts : HolderLevy)
  | ca6703 (facts : HolderLevy)
  | ca11452 (facts : HolderLevy)
  | ca38503 (facts : HolderLevy)
  deriving Repr, ToJson, FromJson

def leviesOnPaymentsPlan : LeviesOnPaymentsQuestion → Plan Effect
  | .ca30315 x => recurringLevyRows "30315" x
  | .ca32387 x => recurringLevyRows "32387" x
  | .ca40155 x => recurringLevyRows "40155" x
  | .ca41123x5 x => recurringLevyRows "41123.5" x
  | .ca43444x2 x => recurringLevyRows "43444.2" x
  | .ca45605 x => recurringLevyRows "45605" x
  | .ca46406 x => recurringLevyRows "46406" x
  | .ca50136 x => recurringLevyRows "50136" x
  | .ca55205 x => recurringLevyRows "55205" x
  | .ca60407 x => recurringLevyRows "60407" x
  | .ca7855 x => recurringLevyRows "7855" x
  | .ca8957 x => recurringLevyRows "8957" x
  | .ca6703 x => recurringLevyRows "6703" x
  | .ca11452 x => recurringLevyRows "11452" x
  | .ca38503 x => recurringLevyRows "38503" x

abbrev leviesOnPaymentsRule := readPlan leviesOnPaymentsPlan
theorem leviesOnPayments_cases (key : String) (x : LeviesOnPaymentsQuestion) (v : Judgments Effect) :
    resolve (leviesOnPaymentsRule key) x = some v ↔ permits (leviesOnPaymentsRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
