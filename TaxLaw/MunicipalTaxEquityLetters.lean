import TaxLaw.TaxEquityLedger
import TaxLaw.CountyEquityExceptions

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive MunicipalTaxEquityQuery where
  | tax98 (x : TaxEquityInputs × ClaraReimbursement)
  | tax98z01 (x : TaxEquityInputs)
  | tax98z02 (x : VenturaCityAward)
  | tax98z1 (x : OrangeAllocation1984)
  deriving Repr, FromJson, ToJson

def agencyEquitySharePlan : MunicipalTaxEquityQuery → Plan Effect
  | .tax98 x => ⟨"98",ordinaryTaxEquity x⟩
  | .tax98z01 x => ⟨"98.01",losAngelesIndependentCity x⟩
  | .tax98z02 x => ⟨"98.02",venturaAward x⟩
  | .tax98z1 x => ⟨"98.1",orangeInitialBases x⟩

abbrev agencyEquityShareRule := readPlan agencyEquitySharePlan
theorem agencyEquityShare_cases (k : String) (q : MunicipalTaxEquityQuery) (v : Judgments Effect) :
    resolve (agencyEquityShareRule k) q = some v ↔ permits (agencyEquityShareRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
