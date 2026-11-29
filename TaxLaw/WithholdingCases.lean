import TaxLaw.Unremitted
namespace TaxLaw.WithholdingCases
open Lean

inductive Task where
  | realHolding (facts : Withheld.Escrow)
  | foreignPay (facts : Withheld.Outbound)
  | partnerHeld (facts : Withheld.Participation)
  | extraPay (facts : Withheld.Bonus)
  | noTaxID (facts : Withheld.Backup)
  | acquiredTrust (facts : Withheld.Transfer)
  | leviedAsset (facts : Withheld.SecurityOrder)
  | holdOrder (facts : Withheld.Continuous)
  | missingEarnings (facts : Withheld.EarningsCase)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | realHolding (r : Withheld.Contract)
  | foreignPay (r : Withheld.Statement)
  | partnerHeld (r : Withheld.HeldBoth)
  | extraPay (r : Withheld.BonusTax)
  | noTaxID (r : Withheld.HeldBoth)
  | acquiredTrust (r : Withheld.TrustReport)
  | leviedAsset (r : Withheld.LiquidationRule)
  | holdOrder (r : Withheld.Attachments)
  | missingEarnings (r : Withheld.Remedy)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .realHolding q => toJson q
    | .foreignPay q => toJson q
    | .partnerHeld q => toJson q
    | .extraPay q => toJson q
    | .noTaxID q => toJson q
    | .acquiredTrust q => toJson q
    | .leviedAsset q => toJson q
    | .holdOrder q => toJson q
    | .missingEarnings q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .realHolding x => return .realHolding (← Withheld.atClosing x)
  | .foreignPay x => return .foreignPay (← Withheld.atSource x)
  | .partnerHeld x => return .partnerHeld (← Withheld.partnership x)
  | .extraPay x => return .extraPay (← Withheld.addPayment x)
  | .noTaxID x => return .noTaxID (← Withheld.backupPay x)
  | .acquiredTrust x => return .acquiredTrust (← Withheld.acquire x)
  | .leviedAsset x => return .leviedAsset (← Withheld.levied x)
  | .holdOrder x => return .holdOrder (← Withheld.attach x)
  | .missingEarnings x => return .missingEarnings (← Withheld.missingRemittance x)
end TaxLaw.WithholdingCases
