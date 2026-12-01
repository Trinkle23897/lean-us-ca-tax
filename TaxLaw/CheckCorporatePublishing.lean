import TaxLaw.CheckCorporateRelief
import TaxLaw.PrintedAndDigitalRights

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

structure PrepaidPaper where
  newspaperOrPeriodical : Bool
  stillInPrepaidSubscriptionTerm : Bool
  subscribedOn : California.Date
  paidOn : California.Date
  deriving Repr, ToJson, FromJson

def PrepaidPaper.eligible (x : PrepaidPaper) :=
  x.newspaperOrPeriodical && x.stillInPrepaidSubscriptionTerm &&
    x.subscribedOn.valid && x.paidOn.valid && max x.subscribedOn.stamp x.paidOn.stamp < 19910715

def PrepaidPaper.Criteria (x : PrepaidPaper) :=
  x.stillInPrepaidSubscriptionTerm ∧ x.newspaperOrPeriodical ∧ x.paidOn.valid ∧
    x.subscribedOn.valid ∧ x.paidOn.stamp ≤ 19910714 ∧ x.subscribedOn.stamp ≤ 19910714

theorem PrepaidPaper.qualified (x : PrepaidPaper) : x.eligible ↔ x.Criteria := by
  simp [eligible,Criteria]
  grind

def prepaidPaper := relief PrepaidPaper.qualified .exemptBoth ⟨true,true,⟨1991,7,14⟩,⟨1991,7,15⟩⟩

structure PromotionalPrint where
  catalogLetterCircularBrochureOrPamphlet : Bool
  principallyPromotingGoodsOrServices : Bool
  printedToPurchasersSpecificRequest : Bool
  additionalOrSupplementalOrder : Bool
  originalOrderPrintedToPurchasersSpecificRequest : Bool
  deliveryBySellerSellerAgentOrBuyerMailingHouse : Bool
  uspsToNewOwnerOrCarrierOnAnyLegOfThatDelivery : Bool
  otherPersonObtainsPossessionAndOwnership : Bool
  recipientGivesDirectOrIndirectConsideration : Bool
  deriving Repr, ToJson, FromJson

def PromotionalPrint.eligible (x : PromotionalPrint) :=
  x.catalogLetterCircularBrochureOrPamphlet && x.principallyPromotingGoodsOrServices &&
   (x.printedToPurchasersSpecificRequest ||
     (x.additionalOrSupplementalOrder && x.originalOrderPrintedToPurchasersSpecificRequest)) && x.deliveryBySellerSellerAgentOrBuyerMailingHouse &&
   x.uspsToNewOwnerOrCarrierOnAnyLegOfThatDelivery && x.otherPersonObtainsPossessionAndOwnership &&
   !x.recipientGivesDirectOrIndirectConsideration

def PromotionalPrint.Criteria (x : PromotionalPrint) :=
  ((x.originalOrderPrintedToPurchasersSpecificRequest ∧ x.additionalOrSupplementalOrder) ∨
   x.printedToPurchasersSpecificRequest) ∧ x.principallyPromotingGoodsOrServices ∧ x.catalogLetterCircularBrochureOrPamphlet ∧
   x.otherPersonObtainsPossessionAndOwnership ∧ ¬x.recipientGivesDirectOrIndirectConsideration ∧
   x.uspsToNewOwnerOrCarrierOnAnyLegOfThatDelivery ∧ x.deliveryBySellerSellerAgentOrBuyerMailingHouse

theorem PromotionalPrint.qualified (x : PromotionalPrint) : x.eligible ↔ x.Criteria := by
  simp [eligible,Criteria]
  grind

def printedAgain : PromotionalPrint := ⟨true,true,false,true,true,true,true,true,false⟩
def promotionalPrint := relief PromotionalPrint.qualified .exemptBoth printedAgain

theorem supplemental_order_and_delivery :
    printedAgain.eligible ∧
    ¬({printedAgain with originalOrderPrintedToPurchasersSpecificRequest := false}).eligible ∧
    ¬({printedAgain with uspsToNewOwnerOrCarrierOnAnyLegOfThatDelivery := false}).eligible := by decide +kernel

structure SingleMailing where
  namesAndAddresses : Bool
  intendedForCirculationByMail : Bool
  writtenOrPrinted : Bool
  deviceToProduceWrittenOrPrintedList : Bool
  contractRestrictsBuyerToOneUse : Bool
  deriving Repr, ToJson, FromJson

def SingleMailing.eligible (x : SingleMailing) :=
  x.contractRestrictsBuyerToOneUse && x.namesAndAddresses && x.intendedForCirculationByMail &&
    (x.writtenOrPrinted || x.deviceToProduceWrittenOrPrintedList)

def SingleMailing.Criteria (x : SingleMailing) :=
  (x.deviceToProduceWrittenOrPrintedList ∨ x.writtenOrPrinted) ∧ x.intendedForCirculationByMail ∧
    x.namesAndAddresses ∧ x.contractRestrictsBuyerToOneUse

theorem SingleMailing.qualified (x : SingleMailing) : x.eligible ↔ x.Criteria := by
  simp [eligible,Criteria]
  grind

def singleMailing := relief SingleMailing.qualified .exemptBoth ⟨true,true,false,true,true⟩

structure StudioBalance where
  excludedSaleLeaseAndUseCents : Nat
  otherwiseTaxableStudioMaterialsCents : Nat
  deriving Repr, ToJson, DecidableEq

def studioGap := "Distinct otherwise taxable studio materials and intangible charges"

def studioReduction (s : SaleExemptionsLaw.MasterSound) :=
  if !s.recordingIndustrySoundMaster then Outcome.outside else
    finding studioGap ((SaleExemptionsLaw.masterGrant s).map fun n => StudioBalance.mk n (s.grossCents-n))

def StudioElements (s : SaleExemptionsLaw.MasterSound) (v : StudioBalance) :=
  s.recordingIndustrySoundMaster ∧
   s.otherwiseTaxableTangibleCents + s.artisticCopyrightAndIntangibleServicesCents ≤ s.grossCents ∧
   v.excludedSaleLeaseAndUseCents + v.otherwiseTaxableStudioMaterialsCents = s.grossCents ∧
   v.otherwiseTaxableStudioMaterialsCents =
     if s.paidToRecordingStudio ∧ s.customerProducesMaster then s.otherwiseTaxableTangibleCents else 0

def StudioScope (s : SaleExemptionsLaw.MasterSound) (v : Outcome StudioBalance) :=
   (¬s.recordingIndustrySoundMaster ∧ v = .outside) ∨
   (s.recordingIndustrySoundMaster ∧ Finding studioGap (StudioElements s) v)

theorem materials_remain_if_production_for_customer (s : SaleExemptionsLaw.MasterSound)
    (v : Outcome StudioBalance) : studioReduction s = v ↔ StudioScope s v := by
  have t (w : StudioBalance) :
      ((SaleExemptionsLaw.masterGrant s).map fun n => StudioBalance.mk n (s.grossCents-n)) = some w ↔
        StudioElements s w := by
    rcases w with ⟨a,b⟩
    simp [StudioElements,SaleExemptionsLaw.masterGrant]
    grind
  cases h : s.recordingIndustrySoundMaster <;> simp [studioReduction,StudioScope,h,found t,eq_comm]

def masterRecords := rule StudioScope studioReduction materials_remain_if_production_for_customer
    ⟨true,true,true,517000,17000,500000⟩

end TaxLaw.CheckCorporate
