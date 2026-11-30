import TaxLaw.PartnershipInterestTransfer

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive PartnershipEntrantsQuery where
  | code721 (x : NoncashContribution)
  | code724 (x : TaxLaw.PropertyPartnerLaw.Later)
  | code731 (x : SecuritiesDistribution)
  | code732 (x : DeliveredLots)
  | code733 (x : TaxLaw.PropertyPartnerLaw.Allocation)
  | code734 (x : TaxLaw.FirmPartner.Delivery)
  | code735 (x : TaxLaw.PropertyPartnerLaw.Later)
  | code736 (x : TaxLaw.PropertyPartnerLaw.Liquidation)
  | code737 (x : RetainedGain)
  | code743 (x : TaxLaw.FirmPartner.Purchase)
  | code751 (x : MemberExchange)
  | code752 (x : NoncashContribution)
  | code755 (x : RetainedDistribution)
  deriving Repr, FromJson, ToJson

def partnerPropertyTransfersPlan : PartnershipEntrantsQuery → Plan Effect
  | .code721 x => ⟨"US:721",memberDeposit x⟩
  | .code724 x => ⟨"US:724",propertyAfterContribution x⟩
  | .code731 x => ⟨"US:731",distributionRules731 x⟩
  | .code732 x => ⟨"US:732",distributedAssetCosts x⟩
  | .code733 x => ⟨"US:733",residualMemberBasis x⟩
  | .code734 x => ⟨"US:734",commonBasisChange x⟩
  | .code735 x => ⟨"US:735",propertyAfterDistribution x⟩
  | .code736 x => ⟨"US:736",paymentToRetiree x⟩
  | .code737 x => ⟨"US:737",retainedAssetAdjustments x⟩
  | .code743 x => ⟨"US:743",saleStepUp x⟩
  | .code751 x => ⟨"US:751",ordinaryOnTransfer x⟩
  | .code752 x => ⟨"US:752",memberLiabilities x⟩
  | .code755 x => ⟨"US:755",adjustmentToProperty x⟩

abbrev partnerPropertyTransfersRule := readPlan partnerPropertyTransfersPlan
theorem partnerPropertyTransfers_cases (k : String) (q : PartnershipEntrantsQuery) (v : Judgments Effect) :
    resolve (partnerPropertyTransfersRule k) q = some v ↔ permits (partnerPropertyTransfersRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
