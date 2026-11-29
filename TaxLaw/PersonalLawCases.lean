import TaxLaw.InvestmentBranches
namespace TaxLaw.PersonalLawCases
open Lean

inductive Task where
  | widowStatus (facts : PersonalLaw.AfterDeath)
  | assetSale28 (facts : PersonalLaw.DirectSale)
  | commonGain (facts : PersonalLaw.TransferInput)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | widowStatus (r : PersonalLaw.SurvivorTax)
  | assetSale28 (r : PersonalLaw.DirectTax)
  | commonGain (r : PersonalLaw.TransferTax)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .widowStatus q => toJson q
    | .assetSale28 q => toJson q
    | .commonGain q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .widowStatus x => return .widowStatus (← PersonalLaw.file x)
  | .assetSale28 x => return .assetSale28 (← PersonalLaw.sellAsset x)
  | .commonGain x => return .commonGain (← PersonalLaw.sellInterest x)
end TaxLaw.PersonalLawCases
