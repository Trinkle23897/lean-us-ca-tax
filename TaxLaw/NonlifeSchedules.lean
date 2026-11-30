import TaxLaw.RegularUnderwriter
import TaxLaw.HealthInsurerSurplus
import TaxLaw.AccidentYearReserves

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive NonlifeScheduleIssue where
  | group831 (x : NonlifeTaxpayer × List Bool)
  | normal832 (x : NonlifeStatement)
  | surplus833 (x : HealthSurplus)
  | earnings834 (x : InvestmentSchedule)
  | counsel835 (x : Insurers.Exchange × Nat)
  | discount846 (x : ReserveLineYear)
  deriving Repr, FromJson, ToJson

def nonlifeSchedulesPlan : NonlifeScheduleIssue → Plan Effect
  | .group831 x => ⟨"US:831",smallCompanyRows x⟩
  | .normal832 x => ⟨"US:832",ordinaryNonlifeRows x⟩
  | .surplus833 x => ⟨"US:833",healthLedgerRows x⟩
  | .earnings834 x => ⟨"US:834",investmentScheduleRows x⟩
  | .counsel835 x => ⟨"US:835",reciprocalRows x⟩
  | .discount846 x => ⟨"US:846",reserveLineRows x⟩

abbrev nonlifeSchedulesRule := readPlan nonlifeSchedulesPlan
theorem nonlifeSchedules_cases (k : String) (q : NonlifeScheduleIssue) (v : Judgments Effect) :
    resolve (nonlifeSchedulesRule k) q = some v ↔ permits (nonlifeSchedulesRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
