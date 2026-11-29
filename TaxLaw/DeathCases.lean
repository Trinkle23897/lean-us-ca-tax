import TaxLaw.SpecialFamilyLand
namespace TaxLaw.DeathCases
open Lean

inductive Task where
  | estateToday (facts : Succession.EstateYear)
  | estateTrustee (facts : Succession.QTax)
  | crossEstate (facts : Succession.ForeignTransfer)
  | giftSplitPair (facts : Succession.TwoDonors)
  | estateFarm (facts : Succession.FarmTransfer)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | estateToday (r : Succession.EstateDetail)
  | estateTrustee (r : Succession.TrusteeBill)
  | crossEstate (r : Succession.Compared)
  | giftSplitPair (r : Succession.TwoBills)
  | estateFarm (r : Succession.RecaptureBill)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .estateToday q => toJson q
    | .estateTrustee q => toJson q
    | .crossEstate q => toJson q
    | .giftSplitPair q => toJson q
    | .estateFarm q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .estateToday x => return .estateToday (← Succession.resolveEstate x)
  | .estateTrustee x => return .estateTrustee (← Succession.payTrustee x)
  | .crossEstate x => return .crossEstate (← Succession.compareForeign x)
  | .giftSplitPair x => return .giftSplitPair (← Succession.jointDonors x)
  | .estateFarm x => return .estateFarm (← Succession.familyUse x)
end TaxLaw.DeathCases
