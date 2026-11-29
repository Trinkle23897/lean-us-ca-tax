import TaxLaw.ReliefAcrossActs
namespace TaxLaw.DamageLawCases
open Lean

inductive Task where
  | holdingAtFailure (facts : DamageLaw.Subscriber)
  | badBankDebts (facts : DamageLaw.LocalNotes)
  | residenceDisaster (facts : DamageLaw.DisasterHouse)
  | textDamage (facts : DamageLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | holdingAtFailure (r : DamageLaw.OwnerStock)
  | badBankDebts (r : DamageLaw.JustDebts)
  | residenceDisaster (r : DamageLaw.RecoveryReturn)
  | textDamage (r : DamageLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .holdingAtFailure q => toJson q
    | .badBankDebts q => toJson q
    | .residenceDisaster q => toJson q
    | .textDamage q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .holdingAtFailure x => return .holdingAtFailure (← DamageLaw.subscribe x)
  | .badBankDebts x => return .badBankDebts (← DamageLaw.companyLoans x)
  | .residenceDisaster x => return .residenceDisaster (← DamageLaw.damagedResidence x)
  | .textDamage x => return .textDamage (DamageLaw.consequence x)
end TaxLaw.DamageLawCases
