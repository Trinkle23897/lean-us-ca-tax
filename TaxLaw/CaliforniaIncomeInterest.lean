import TaxLaw.InterestOnUnpaidPortions
import TaxLaw.DisasterInterestAndNotices
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive IncomeInterestClockQuestion where
  | ca19101 (facts : TaxPortion)
  | ca19109 (facts : DisasterInterestDay)
  | ca19116 (facts : IncomeItemDelay)
  | ca19117 (facts : IndividualInterestNotice)
  deriving Repr, ToJson, FromJson

def incomeInterestClockPlan : IncomeInterestClockQuestion → Plan Effect
  | .ca19101 x => stateDebtRows "19101" x
  | .ca19109 x => incomeEmergencyRows "19109" x
  | .ca19116 x => incomeDelayRows "19116" x
  | .ca19117 x => noticeInformationRows "19117" x

abbrev incomeInterestClockRule := readPlan incomeInterestClockPlan
theorem incomeInterestClock_cases (key : String) (x : IncomeInterestClockQuestion) (v : Judgments Effect) :
    resolve (incomeInterestClockRule key) x = some v ↔ permits (incomeInterestClockRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
