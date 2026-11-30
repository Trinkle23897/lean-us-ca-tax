import TaxLaw.LocalAgencyExchanges
import TaxLaw.FireAndAnnexationRevenue
import TaxLaw.JurisdictionTransferProceedings

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive TaxBoundaryExchangeQuery where
  | tax99 (x : JurisdictionResolution)
  | tax99z01 (x : NewDistrictService × AreaRevenueTransfer)
  | tax99z02 (x : AgencyResolution)
  | tax99z03 (x : RiversideExchange)
  | tax99z1 (x : AgencyResolution)
  | tax99z3 (x : DevelopmentAnnexation)
  deriving Repr, FromJson, ToJson

def areaResolutionExchangePlan : TaxBoundaryExchangeQuery → Plan Effect
  | .tax99 x => ⟨"99",boundaryProceedings x⟩
  | .tax99z01 x => ⟨"99.01",serviceSupplement x⟩
  | .tax99z02 x => ⟨"99.02",generalTaxTransfer x⟩
  | .tax99z03 x => ⟨"99.03",riversideProtection x⟩
  | .tax99z1 x => ⟨"99.1",sanitationExchange x⟩
  | .tax99z3 x => ⟨"99.3",developmentRevenueSplit x⟩

abbrev areaResolutionExchangeRule := readPlan areaResolutionExchangePlan
theorem areaResolutionExchange_cases (k : String) (q : TaxBoundaryExchangeQuery) (v : Judgments Effect) :
    resolve (areaResolutionExchangeRule k) q = some v ↔ permits (areaResolutionExchangeRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
