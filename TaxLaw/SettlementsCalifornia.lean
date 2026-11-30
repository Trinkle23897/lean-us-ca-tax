import TaxLaw.FireSettlementConditions
import TaxLaw.EnvironmentalSettlementClaims

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive VictimProtection where
  | tax17138z5 (x : FireInState)
  | tax17138z6 (x : FireInState)
  | tax17138z7 (x : FireInState)
  | tax24309z1 (x : FireInState)
  | tax24309z2 (x : FireInState)
  | tax24309z3 (x : FireInState)
  | tax24309z6 (x : FireInState)
  | tax24309z7 (x : FireInState)
  | tax17138z4 (x : KastSettlement)
  | tax24308z8 (x : KastSettlement)
  | tax17157z5 (x : TaxLaw.ProtectedLaw.CanyonFacts)
  | tax24309z9 (x : TaxLaw.ProtectedLaw.CanyonFacts)
  | tax24308z10 (x : FireHardening)
  deriving Repr, FromJson, ToJson

def environmentalAwardsPlan : VictimProtection → Plan Effect
  | .tax17138z5 x => ⟨"17138.5",fireConditions false .trust x⟩
  | .tax17138z6 x => ⟨"17138.6",fireConditions false .edison x⟩
  | .tax17138z7 x => ⟨"17138.7",fireConditions false .general x⟩
  | .tax24309z1 x => ⟨"24309.1",fireConditions true .edison x⟩
  | .tax24309z2 x => ⟨"24309.2",fireConditions true .general x⟩
  | .tax24309z3 x => ⟨"24309.3",fireConditions true .trust x⟩
  | .tax24309z6 x => ⟨"24309.6",fireConditions true .kincade x⟩
  | .tax24309z7 x => ⟨"24309.7",fireConditions true .zogg x⟩
  | .tax17138z4 x => ⟨"17138.4",remediationRows false x⟩
  | .tax24308z8 x => ⟨"24308.8",remediationRows true x⟩
  | .tax17157z5 x => ⟨"17157.5",yearOfCanyonEvent x⟩
  | .tax24309z9 x => ⟨"24309.9",yearOfCanyonEvent x⟩
  | .tax24308z10 x => ⟨"24308.10",mitigationFirmRows x⟩

abbrev environmentalAwardsRule := readPlan environmentalAwardsPlan
theorem environmentalAwards_cases (k : String) (q : VictimProtection) (v : Judgments Effect) :
    resolve (environmentalAwardsRule k) q = some v ↔ permits (environmentalAwardsRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
