import TaxLaw.SatisfactionByIncomeCredit
import TaxLaw.TaxYearCollectionLimit
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive SatisfactionByCreditQuestion where
  | ca19107 (facts : DeficiencyCredit)
  | ca19108 (facts : DeficiencyCredit)
  | ca19113 (facts : InterestCreditDay)
  deriving Repr, ToJson, FromJson

def satisfactionByCreditPlan : SatisfactionByCreditQuestion → Plan Effect
  | .ca19107 x => crossCreditRows "19107" x
  | .ca19108 x => crossCreditRows "19108" x
  | .ca19113 x => offsetDayRows "19113" x

abbrev satisfactionByCreditRule := readPlan satisfactionByCreditPlan
theorem satisfactionByCredit_cases (key : String) (x : SatisfactionByCreditQuestion) (v : Judgments Effect) :
    resolve (satisfactionByCreditRule key) x = some v ↔ permits (satisfactionByCreditRule key) x v :=
  prescribed_effect _ _ _

inductive TaxYearCollectionQuestion where
  | ca19114 (facts : IncomeCollectionStatus)
  | ca19255 (facts : IncomeCollectionStatus)
  deriving Repr, ToJson, FromJson

def taxYearCollectionPlan : TaxYearCollectionQuestion → Plan Effect
  | .ca19114 x => stateTaxLimitRows "19114" x
  | .ca19255 x => stateTaxLimitRows "19255" x

abbrev taxYearCollectionRule := readPlan taxYearCollectionPlan
theorem taxYearCollection_cases (key : String) (x : TaxYearCollectionQuestion) (v : Judgments Effect) :
    resolve (taxYearCollectionRule key) x = some v ↔ permits (taxYearCollectionRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
