import TaxLaw.PaidAssets
namespace TaxLaw.SpecialAssetsCases
open Lean

inductive Task where
  | airMarket (facts : SpecialAssets.Aircraft)
  | racehorse (facts : SpecialAssets.Horse)
  | rentLot (facts : SpecialAssets.Manufactured)
  | assessorAdvice (facts : SpecialAssets.Request)
  | specialSALTPaid (facts : SpecialAssets.PersonalBill)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | airMarket (r : SpecialAssets.AirRoll)
  | racehorse (r : SpecialAssets.HorseResult)
  | rentLot (r : SpecialAssets.UnitBill)
  | assessorAdvice (r : SpecialAssets.Advice)
  | specialSALTPaid (r : SpecialAssets.Paired)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .airMarket q => toJson q
    | .racehorse q => toJson q
    | .rentLot q => toJson q
    | .assessorAdvice q => toJson q
    | .specialSALTPaid q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .airMarket x => return .airMarket (← SpecialAssets.aircraftRoll x)
  | .racehorse x => return .racehorse (← SpecialAssets.horseTax x)
  | .rentLot x => return .rentLot (← SpecialAssets.mobile x)
  | .assessorAdvice x => return .assessorAdvice (SpecialAssets.relief x)
  | .specialSALTPaid x => return .specialSALTPaid (← SpecialAssets.personalPaid x)
end TaxLaw.SpecialAssetsCases
