import TaxLaw.CompanyBusinessTests
import TaxLaw.Revivor

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California CompanyLife

structure FilingOfRevivor where
  suspensionBegan : Date
  cure : Cure
  authorizedCollectionRevivor : Bool
  mailingOrOriginalComplianceFindingIncorrect : Bool
  deriving Repr, FromJson, ToJson

def publicRevivalDate (x : FilingOfRevivor) : Option Date := do
  let c := x.cure
  let d ← c.certificate
  guard (d.valid && x.suspensionBegan.valid && x.suspensionBegan.stamp ≤ d.stamp)
  if x.authorizedCollectionRevivor then
    return if c.ftbRestoredAsError then x.suspensionBegan else d
  effectiveRevival x.suspensionBegan c

def correctedRevivorRows (x : FilingOfRevivor) : List Finding :=
  let r := publicRevivalDate x
  [instructionIf x.cure.certificate.isSome "FTB sends the revived name and entity number to Secretary of State.",
   instructionIf r.isSome "Publish name, number, revival of powers, rights and privileges and effective date." ++
      optionalDate r ++ reviewIf (r.isNone && x.cure.certificate.isSome) "Verify dates and authority.",
   instructionIf (r.isSome && x.cure.ftbRestoredAsError) "Record restored. Treat prior suspension or forfeiture as never having occurred.",
   instructionIf x.mailingOrOriginalComplianceFindingIncorrect "Publish revised findings on §23304.1(d) 60-day notice."]

def standingCostRows (cost : Nat) : List Finding :=
  [instructionIf true "FTB may issue a letter verifying California business status at reasonable departmental cost." ++ amountIf true cost,
   instructionIf true "Account for actual receipts under §19604."]

def correctedCertificate (errorByFTB : Bool) : FilingOfRevivor :=
  ⟨⟨2025,1,10⟩,⟨true,true,true,false,true,some ⟨2025,4,25⟩,errorByFTB⟩,false,true⟩

theorem demand_revision_alone_prospective :
    publicRevivalDate (correctedCertificate false) = some ⟨2025,4,25⟩ ∧
    publicRevivalDate (correctedCertificate true) = some ⟨2025,1,10⟩ := by decide +kernel
end TaxLaw.CorporateEarningsLaw
