import TaxLaw.TobaccoAssessment
namespace TaxLaw.TobaccoCases
open Lean

inductive Task where
  | pairedRoll (facts : TobaccoLaw.Lot)
  | ecigReceipt (facts : TobaccoLaw.Checkout)
  | tobaccoTrade (facts : TobaccoLaw.Premises)
  | tobBreach (facts : TobaccoLaw.Offense)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | pairedRoll (r : TobaccoLaw.Charges)
  | ecigReceipt (r : TobaccoLaw.SplitTax)
  | tobaccoTrade (r : TobaccoLaw.LicenseTax)
  | tobBreach (r : TobaccoLaw.Assessment)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .pairedRoll q => toJson q
    | .ecigReceipt q => toJson q
    | .tobaccoTrade q => toJson q
    | .tobBreach q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .pairedRoll x => return .pairedRoll (← TobaccoLaw.rolls x)
  | .ecigReceipt x => return .ecigReceipt (← TobaccoLaw.checkSale x)
  | .tobaccoTrade x => return .tobaccoTrade (← TobaccoLaw.charge x)
  | .tobBreach x => return .tobBreach (TobaccoLaw.sanctions x)
end TaxLaw.TobaccoCases
