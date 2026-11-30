import TaxLaw.DischargingResaleObligations
namespace TaxLaw.RetailTransactionsLaw
open Lean
open SalesAct
deriving instance Repr,ToJson,FromJson for Auction,SalesAct.Use,FalseResale,Inventory

structure SpecialLessor where
   leases6023Equipment : Bool
   exemptUnder6352 : Bool
   ordinarilyMayIssue : Bool
   reportingFairRentalValueOnly : Bool
   pendingMergerOrAcquisitionWhenSectionTookEffect : Bool
   deriving Repr,ToJson,FromJson

def limitedUse (p : SpecialLessor) :=
   (p.leases6023Equipment && !p.exemptUnder6352 && !p.ordinarilyMayIssue &&
     p.reportingFairRentalValueOnly,p.pendingMergerOrAcquisitionWhenSectionTookEffect)

theorem certificate_for_fair_rent (p : SpecialLessor) (v : Bool × Bool) :
   some (limitedUse p)=some v ↔
      (v.1 ↔ p.leases6023Equipment ∧ ¬p.exemptUnder6352 ∧
           ¬p.ordinarilyMayIssue ∧ p.reportingFairRentalValueOnly) ∧
      v.2=p.pendingMergerOrAcquisitionWhenSectionTookEffect := by
   cases v; simp [limitedUse];grind

def specialAuction (x : Auction) :=
    x.auctionOrLicensedDismantler && x.coveredMobileCoachVehicleTrailerOrSalvage

def auctionDecision (x : Auction) : ProofResult :=
    if !specialAuction x then .beyondPresumption
    else if accepts x then .certificateRelief
    else if x.alternativeRebuttalUnderBoardRules then .sellerProvedOtherwise else .burdenNotMet

theorem only_certified_buyer_or_alternative (x : Auction) (v : ProofResult) :
    some (auctionDecision x)=some v ↔
     (v = .beyondPresumption ↔ ¬specialAuction x) ∧
     (v = .certificateRelief ↔ specialAuction x ∧
         x.certifiesAuthorizedDealerDismantlerRepairerOrProcessor ∧ x.timelyPrescribedForm ∧
         x.licenseInformationWhereRequired ∧ x.permitOrSufficientNoSalesExplanation) ∧
     (v = .sellerProvedOtherwise ↔ specialAuction x ∧ ¬accepts x ∧ x.alternativeRebuttalUnderBoardRules) ∧
     (v = .burdenNotMet ↔ specialAuction x ∧ ¬accepts x ∧ ¬x.alternativeRebuttalUnderBoardRules) := by
    cases v <;> simp [auctionDecision,accepts] <;> grind

def falseDocument (p : FalseResale) :=
    if p.knowinglyGaveCertificateForNonResale && !p.exception6012_8or9 then misuse p
    else (0,0,false)

theorem person_fine_per_purchase (p : FalseResale) (v : Nat × Nat × Bool) :
    some (falseDocument p)=some v ↔
     let liable := p.knowinglyGaveCertificateForNonResale ∧ ¬p.exception6012_8or9
     v.1=(if liable then p.ordinaryTaxCents else 0) ∧
     v.2.1=(if liable ∧ (p.personalGain ∨ p.evadeTax) then max 50000 ((p.ordinaryTaxCents+5)/10) else 0) ∧
     (v.2.2 ↔ liable ∧ p.evadeTax) := by
    rcases v with ⟨_,_,_⟩;simp [falseDocument,misuse];grind

/-- The qualified buyer classes include authorized out-of-state
    dealers, dismantlers, auto repair dealers and scrap processors. -/
def atAuction (otherProof : Bool) : Auction := ⟨true,true,true,true,false,true,otherProof⟩
end TaxLaw.RetailTransactionsLaw
