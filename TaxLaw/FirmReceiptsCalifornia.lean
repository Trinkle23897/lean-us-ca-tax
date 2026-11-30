import TaxLaw.CompanyAndCooperativeReceipts
import TaxLaw.CompanyConditionalInclusions

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive CaliforniaCompanyInclusions where
  | tax24251 (x : TaxLaw.SmallFirm.Years)
  | tax24271 (x : CompanyGross)
  | tax24272z5 (x : CaliforniaFleetFund)
  | tax17088z3 (x : CaliforniaFleetFund)
  | tax24273 (x : PledgedCCC)
  | tax24273z5 (x : TaxLaw.Listed.Patronage)
  | tax17086 (x : TaxLaw.Listed.Patronage)
  | tax24305 (x : TaxLaw.Proceeds.Death)
  | tax24307 (x : CompanyDischarge)
  | tax24309z5 (x : TaxLaw.Lender.Buildout)
  | tax24320 (x : TaxLaw.NonDomestic.Vessel)
  | tax24321 (x : TaxLaw.NonDomestic.Vessel)
  | tax24324 (x : TaxLaw.CompanyGroupLaw.ConstructionAid)
  deriving Repr, FromJson, ToJson

def enterpriseGrossSourcesPlan : CaliforniaCompanyInclusions → Plan Effect
  | .tax24251 x => ⟨"24251",throughChangeOfLaw x⟩
  | .tax24271 x => ⟨"24271",stateCorporateInclusions x⟩
  | .tax24272z5 x => ⟨"24272.5",maritimeReceipts true x⟩
  | .tax17088z3 x => ⟨"17088.3",maritimeReceipts false x⟩
  | .tax24273 x => ⟨"24273",pledgeForCommodities x⟩
  | .tax24273z5 x => ⟨"24273.5",allocationInKind x⟩
  | .tax17086 x => ⟨"17086",allocationInKind x⟩
  | .tax24305 x => ⟨"24305",businessDeathRows x⟩
  | .tax24307 x => ⟨"24307",canceledDebtStateRows x⟩
  | .tax24309z5 x => ⟨"24309.5",retailTenantStateRows x⟩
  | .tax24320 x => ⟨"24320",treatyCarriageRows x⟩
  | .tax24321 x => ⟨"24321",localCarriageRows x⟩
  | .tax24324 x => ⟨"24324",historicUtilityCapital x⟩

abbrev enterpriseGrossSourcesRule := readPlan enterpriseGrossSourcesPlan
theorem enterpriseGrossSources_cases (k : String) (q : CaliforniaCompanyInclusions) (v : Judgments Effect) :
    resolve (enterpriseGrossSourcesRule k) q = some v ↔ permits (enterpriseGrossSourcesRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
