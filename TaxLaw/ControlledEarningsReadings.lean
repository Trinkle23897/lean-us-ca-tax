import TaxLaw.WhatCountsUnderSubpartF

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive RestrictedEarnings where
  | qualified952 (x : CappedCompany)
  | branch964 (x : ControlledBranchYear)
  | growth970 (x : ForeignExportTrade)
  | sales971 (x : ForeignExportTrade)
  deriving Repr, FromJson, ToJson

def operatingDeficitsPlan : RestrictedEarnings → Plan Effect
  | .qualified952 x => ⟨"US:952",companyEarningsRows x⟩
  | .branch964 x => ⟨"US:964",foreignBranchRows x⟩
  | .growth970 x => ⟨"US:970",promotionAndGrowth x⟩
  | .sales971 x => ⟨"US:971",oldTradeFindings x⟩

abbrev operatingDeficitsRule := readPlan operatingDeficitsPlan
theorem operatingDeficits_cases (k : String) (q : RestrictedEarnings) (v : Judgments Effect) :
    resolve (operatingDeficitsRule k) q = some v ↔ permits (operatingDeficitsRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
