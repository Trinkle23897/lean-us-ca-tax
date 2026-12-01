import TaxLaw.CheckCorporateRetailFindings
import TaxLaw.ResaleStockAndFuel

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck RetailTransactionsLaw

def salePresumption := established "Situs, resale certificate and alternative evidence"
  (taxable_until_proved false) (dutyRecord true false)
def usePresumption := established "California delivery, resale certificate and alternative evidence"
  (taxable_until_proved true) (dutyRecord false true)
def ordinaryResale := established "Timely statutory or regulatory resale certificate"
  requirements_and_explanation (Conditional.ordinaryDoc true)
def fairRentalOnly := established "Mobile equipment, §6352 and purpose of the certificate"
  certificate_for_fair_rent ⟨true,false,false,true,false⟩
def fuelRefundCertificate := established "Prior and current purchase percentages, excise, location and use period"
  period_of_fuel_use (JointCondition.fuelRefund 51 true)

/-- §6092.5 requires the additional purchaser certification even
    where an ordinary resale document would otherwise suffice. -/
inductive AuctionBuyer where
  | dealer | dismantler | automotiveRepairDealer | scrapMetalProcessor | other
  deriving Repr, ToJson, FromJson, DecidableEq

structure AuctionEvidence where
  saleAtAuction : Bool
  sellerLicensedDismantler : Bool
  asset : Transport.Asset
  salvageCertificateVehicle11515 : Bool
  classCertifiedUnderStateOrForeignLaw : AuctionBuyer
  licenseOrRegistrationNumberOnCertificate : Bool
  document : Option Conditional.ProofOfResale
  alternativeRebuttalByBoardMethod : Bool
  deriving Repr, ToJson, FromJson

def qualifiedSeller (x : AuctionEvidence) := x.saleAtAuction || x.sellerLicensedDismantler
def coveredAuction (x : AuctionEvidence) :=
  qualifiedSeller x && (Transport.land x.asset || x.salvageCertificateVehicle11515)

def additionalNumber (x : AuctionEvidence) :=
  x.classCertifiedUnderStateOrForeignLaw == .scrapMetalProcessor ||
    x.licenseOrRegistrationNumberOnCertificate

def auctionPaper (p : Conditional.ProofOfResale) :=
  Conditional.protectedByCertificate p &&
    (p.permit == .issued true || p.permit == .noneRequiredNoSalesHere true)

def canTakeCertificate (x : AuctionEvidence) :=
  x.classCertifiedUnderStateOrForeignLaw != .other && additionalNumber x && x.document.any auctionPaper

def AuthorizedBuyer (x : AuctionEvidence) :=
  (x.classCertifiedUnderStateOrForeignLaw = .scrapMetalProcessor ∨
    (x.licenseOrRegistrationNumberOnCertificate ∧
      x.classCertifiedUnderStateOrForeignLaw ∈ [AuctionBuyer.dealer,.dismantler,.automotiveRepairDealer])) ∧
    ∃ p, x.document = some p ∧ Conditional.protectedByCertificate p ∧
      (p.permit = .noneRequiredNoSalesHere true ∨ p.permit = .issued true)

theorem additional_qualifications (x : AuctionEvidence) :
    canTakeCertificate x ↔ AuthorizedBuyer x := by
  cases b : x.classCertifiedUnderStateOrForeignLaw <;> cases h : x.document <;>
    simp [canTakeCertificate,AuthorizedBuyer,additionalNumber,auctionPaper,b,h] <;> grind

structure AuctionDisposition where
  sellerMustRejectThisClassOfBuyer : Bool
  presumption : ProofResult
  deriving Repr, ToJson, DecidableEq

def atVehicleAuction (x : AuctionEvidence) : AuctionDisposition :=
  let status := if !coveredAuction x then ProofResult.beyondPresumption else
    if canTakeCertificate x then .certificateRelief else
    if x.alternativeRebuttalByBoardMethod then .sellerProvedOtherwise else .burdenNotMet
  ⟨coveredAuction x && x.classCertifiedUnderStateOrForeignLaw == .other,status⟩

def VehicleAuction (x : AuctionEvidence) :=
  (Transport.registered x.asset ∨ Transport.identified x.asset ∨ Transport.trailer x.asset ∨
    x.salvageCertificateVehicle11515) ∧ (x.sellerLicensedDismantler ∨ x.saleAtAuction)

def AuctionDuty (x : AuctionEvidence) (v : AuctionDisposition) :=
  (v.sellerMustRejectThisClassOfBuyer ↔
     VehicleAuction x ∧ x.classCertifiedUnderStateOrForeignLaw = .other) ∧
  match v.presumption with
    | .beyondPresumption => ¬VehicleAuction x
    | .certificateRelief => VehicleAuction x ∧ AuthorizedBuyer x
    | .sellerProvedOtherwise => VehicleAuction x ∧ ¬AuthorizedBuyer x ∧ x.alternativeRebuttalByBoardMethod
    | .burdenNotMet => VehicleAuction x ∧ ¬AuthorizedBuyer x ∧ ¬x.alternativeRebuttalByBoardMethod

theorem proper_certificate_or_substitute (x : AuctionEvidence) (v : AuctionDisposition) :
    some (atVehicleAuction x) = some v ↔ AuctionDuty x v := by
  have c : coveredAuction x ↔ VehicleAuction x := by
    simp [VehicleAuction,coveredAuction,qualifiedSeller,Transport.land]
    grind
  rcases v with ⟨b,r⟩
  cases r <;> simp [atVehicleAuction,AuctionDuty,←c,←additional_qualifications] <;> grind

def salvageBuyer : AuctionEvidence :=
  ⟨true,false,.vehicle false false false,true,.dismantler,true,some (Conditional.ordinaryDoc true),false⟩

def salvageResale := established "Certification of dealer, dismantler, automotive repair or scrap metal authority"
  proper_certificate_or_substitute salvageBuyer

theorem substitute_proof_survives_certificate_bar :
    (atVehicleAuction salvageBuyer).presumption = .certificateRelief ∧
    atVehicleAuction {salvageBuyer with
       classCertifiedUnderStateOrForeignLaw := .other
       alternativeRebuttalByBoardMethod := true} = ⟨true,.sellerProvedOtherwise⟩ := by decide +kernel

end TaxLaw.CheckCorporate
