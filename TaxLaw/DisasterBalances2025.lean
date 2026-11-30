import TaxLaw.StateExcessDisasterReturns

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive CountyDamage where
  | tax17207 (x : TaxLaw.Loss.ReliefCheck)
  | tax24347z5 (x : TaxLaw.Loss.ReliefCheck)
  | tax17207z2 (x : TaxLaw.Loss.ReliefCheck)
  | tax24347z7 (x : TaxLaw.Loss.ReliefCheck)
  | tax17207z3 (x : TaxLaw.Loss.ReliefCheck)
  | tax24347z8 (x : TaxLaw.Loss.ReliefCheck)
  | tax17207z6 (x : TaxLaw.Loss.ReliefCheck)
  | tax24347z9 (x : TaxLaw.Loss.ReliefCheck)
  | tax17207z7 (x : TaxLaw.Loss.ReliefCheck)
  | tax24347z6 (x : TaxLaw.Loss.ReliefCheck)
  | tax17207z8 (x : TaxLaw.Loss.ReliefCheck)
  | tax24347z10 (x : TaxLaw.Loss.ReliefCheck)
  | tax17207z11 (x : TaxLaw.Loss.ReliefCheck)
  | tax24347z11 (x : TaxLaw.Loss.ReliefCheck)
  | tax17207z12 (x : TaxLaw.Loss.ReliefCheck)
  | tax24347z12 (x : TaxLaw.Loss.ReliefCheck)
  | tax17207z13 (x : TaxLaw.Loss.ReliefCheck)
  | tax24347z13 (x : TaxLaw.Loss.ReliefCheck)
  | tax17207z4 (x : DamageEvidence)
  | tax24347z4 (x : DamageEvidence)
  | tax24347z14 (x : TaxLaw.DamageLaw.StateLoss)
  deriving Repr, FromJson, ToJson

def carryLocalDisasterPlan : CountyDamage → Plan Effect
  | .tax17207 x => ⟨"17207",countyCarryRows 1 43 false x⟩
  | .tax24347z5 x => ⟨"24347.5",countyCarryRows 1 43 true x⟩
  | .tax17207z2 x => ⟨"17207.2",countyCarryRows 44 44 false x⟩
  | .tax24347z7 x => ⟨"24347.7",countyCarryRows 44 44 true x⟩
  | .tax17207z3 x => ⟨"17207.3",countyCarryRows 45 45 false x⟩
  | .tax24347z8 x => ⟨"24347.8",countyCarryRows 45 45 true x⟩
  | .tax17207z6 x => ⟨"17207.6",countyCarryRows 46 49 false x⟩
  | .tax24347z9 x => ⟨"24347.9",countyCarryRows 46 49 true x⟩
  | .tax17207z7 x => ⟨"17207.7",countyCarryRows 50 50 false x⟩
  | .tax24347z6 x => ⟨"24347.6",countyCarryRows 50 50 true x⟩
  | .tax17207z8 x => ⟨"17207.8",countyCarryRows 51 51 false x⟩
  | .tax24347z10 x => ⟨"24347.10",countyCarryRows 51 51 true x⟩
  | .tax17207z11 x => ⟨"17207.11",countyCarryRows 52 52 false x⟩
  | .tax24347z11 x => ⟨"24347.11",countyCarryRows 52 52 true x⟩
  | .tax17207z12 x => ⟨"17207.12",countyCarryRows 53 53 false x⟩
  | .tax24347z12 x => ⟨"24347.12",countyCarryRows 53 53 true x⟩
  | .tax17207z13 x => ⟨"17207.13",countyCarryRows 54 54 false x⟩
  | .tax24347z13 x => ⟨"24347.13",countyCarryRows 54 54 true x⟩
  | .tax17207z4 x => ⟨"17207.4",evidence165Rows x⟩
  | .tax24347z4 x => ⟨"24347.4",evidence165Rows x⟩
  | .tax24347z14 x => ⟨"24347.14",proclaimedCompanyLoss x⟩

abbrev carryLocalDisasterRule := readPlan carryLocalDisasterPlan
theorem carryLocalDisaster_cases (k : String) (q : CountyDamage) (v : Judgments Effect) :
    resolve (carryLocalDisasterRule k) q = some v ↔ permits (carryLocalDisasterRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
