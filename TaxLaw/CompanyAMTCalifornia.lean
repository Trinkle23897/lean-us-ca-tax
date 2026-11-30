import TaxLaw.AlternativeMinimumEarnings

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive MinimumReturns where
  | tax23400 (x : TaxLaw.Alt.CATax)
  | tax17063 (x : TaxLaw.MinimumLaw.PriorYears)
  | tax23453 (x : TaxLaw.MinimumLaw.PriorYears)
  | tax23455 (x : StateMinimumYear)
  | tax23456 (x : ACEAdjustments)
  | tax23457 (x : List TaxLaw.Alt.OldProperty × Nat)
  | tax23459 (x : Nat)
  deriving Repr, FromJson, ToJson

def minimumReturnsCAPlan : MinimumReturns → Plan Effect
  | .tax23400 x => ⟨"23400",appliesCorporateAMT x⟩
  | .tax17063 x => ⟨"17063",minimumBalanceRows false x⟩
  | .tax23453 x => ⟨"23453",minimumBalanceRows true x⟩
  | .tax23455 x => ⟨"23455",tentativeRateRows x⟩
  | .tax23456 x => ⟨"23456",aceStateRows x⟩
  | .tax23457 x => ⟨"23457",preferenceRowsForCompany x⟩
  | .tax23459 x => ⟨"23459",interestCostsAMT x⟩

abbrev minimumReturnsCARule := readPlan minimumReturnsCAPlan
theorem minimumReturnsCA_cases (k : String) (q : MinimumReturns) (v : Judgments Effect) :
    resolve (minimumReturnsCARule k) q = some v ↔ permits (minimumReturnsCARule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
