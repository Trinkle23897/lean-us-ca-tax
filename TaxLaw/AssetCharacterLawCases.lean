import TaxLaw.CharacterUnderTwoLaws
namespace TaxLaw.AssetCharacterLawCases
open Lean

inductive Task where
  | inventor (facts : AssetCharacterLaw.Invention)
  | textAssetCharacter (facts : AssetCharacterLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | inventor (r : AssetCharacterLaw.Return)
  | textAssetCharacter (r : AssetCharacterLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .inventor q => toJson q
    | .textAssetCharacter q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .inventor x => return .inventor (← AssetCharacterLaw.invention x)
  | .textAssetCharacter x => return .textAssetCharacter (AssetCharacterLaw.consequence x)
end TaxLaw.AssetCharacterLawCases
