import TaxLaw.CalifornianShareOfGroup
import TaxLaw.SpecialIndustryAssignments

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive CaliforniaPartition where
  | tax25101 (x : TaxLaw.Multistate.Division)
  | tax25101z3 (x : TaxLaw.CompanyGroupLaw.AircraftYear)
  | tax25106z5 (x : TaxLaw.CompanyGroupLaw.AgencyAction)
  | tax25107 (x : OutsideBanking)
  | tax25120 (x : TaxLaw.CompanyGroupLaw.ReceiptsYear × TaxLaw.CompanyGroupLaw.Interstate)
  | tax25124 (x : TaxLaw.Multistate.Allocated)
  | tax25125 (x : TaxLaw.Multistate.Allocated)
  | tax25127 (x : TaxLaw.CompanyGroupLaw.RoyaltyPeriod)
  | tax25128 (x : TaxLaw.CompanyGroupLaw.FormulaYear × Nat)
  | tax25128z9 (x : TaxLaw.CompanyGroupLaw.FactorItem)
  | tax25133 (x : TaxLaw.Multistate.Pay)
  | tax25135 (x : Nat × TaxLaw.CompanyGroupLaw.Shipment)
  | tax25136 (x : Nat × List (TaxLaw.Multistate.WhereSold × Nat))
  | tax25136z1 (x : TaxLaw.CompanyGroupLaw.CableNetwork)
  | tax25137 (x : TaxLaw.CompanyGroupLaw.EquitableRequest)
  | tax25140 (x : TaxLaw.CompanyGroupLaw.Context)
  | tax25141 (x : TaxLaw.Team.Case)
  deriving Repr, FromJson, ToJson

def whereGroupIncomeGoesPlan : CaliforniaPartition → Plan Effect
  | .tax25101 x => ⟨"25101",homeOfIncomeRows x⟩
  | .tax25101z3 x => ⟨"25101.3",specialFlightRows x⟩
  | .tax25106z5 x => ⟨"25106.5",lawfulAdministration x⟩
  | .tax25107 x => ⟨"25107",bankUnitRows x⟩
  | .tax25120 x => ⟨"25120",businessSourceRows x⟩
  | .tax25124 x => ⟨"25124",rentAssignment x⟩
  | .tax25125 x => ⟨"25125",capitalAssignment x⟩
  | .tax25127 x => ⟨"25127",intangibleLicense x⟩
  | .tax25128 x => ⟨"25128",formulaScheduleRows x⟩
  | .tax25128z9 x => ⟨"25128.9",apportionedOnly x⟩
  | .tax25133 x => ⟨"25133",localPayrollRows x⟩
  | .tax25135 x => ⟨"25135",goodsShippedRows x⟩
  | .tax25136 x => ⟨"25136",marketShares x⟩
  | .tax25136z1 x => ⟨"25136.1",networkShareRows x⟩
  | .tax25137 x => ⟨"25137",alternativeAssignment x⟩
  | .tax25140 x => ⟨"25140",separatelyBookedDividends x⟩
  | .tax25141 x => ⟨"25141",sportsTeamRows x⟩

abbrev whereGroupIncomeGoesRule := readPlan whereGroupIncomeGoesPlan
theorem whereGroupIncomeGoes_cases (k : String) (q : CaliforniaPartition) (v : Judgments Effect) :
    resolve (whereGroupIncomeGoesRule k) q = some v ↔ permits (whereGroupIncomeGoesRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
