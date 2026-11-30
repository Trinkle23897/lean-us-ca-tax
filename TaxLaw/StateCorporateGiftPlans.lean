import TaxLaw.TimingOfCompanyGifts
import TaxLaw.HistoricalEquipmentGifts

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive CorporateGivingEvent where
  | tax24357 (x : CompanyTransferCA)
  | tax24357z1 (x : TangibleGiftSale)
  | tax24357z2 (x : Charity.Partial)
  | tax24357z4 (x : Charity.Liability)
  | tax24357z7 (x : StateEasement)
  | tax24357z8 (x : EquipmentGift)
  | tax24357z9 (x : EquipmentGift)
  | tax24357z10 (x : StadiumPayment)
  | tax24358 (x : CorporateGivingBase)
  | tax24359 (x : Charity.Organization)
  | tax24359z1 (x : (Nat × Bool × Bool × Bool))
  deriving Repr, FromJson, ToJson

def corporateGivingEventsPlan : CorporateGivingEvent → Plan Effect
  | .tax24357 x => ⟨"24357",companyTransferRows x⟩
  | .tax24357z1 x => ⟨"24357.1",donatedPropertyRows x⟩
  | .tax24357z2 x => ⟨"24357.2",partialRows x⟩
  | .tax24357z4 x => ⟨"24357.4",attachedLiabilityRows x⟩
  | .tax24357z7 x => ⟨"24357.7",landPurposeRows x⟩
  | .tax24357z8 x => ⟨"24357.8",researchGiftRows x⟩
  | .tax24357z9 x => ⟨"24357.9",computerGiftRows x⟩
  | .tax24357z10 x => ⟨"24357.10",stadiumRows x⟩
  | .tax24358 x => ⟨"24358",annualGivingRows x⟩
  | .tax24359 x => ⟨"24359",corporationDoneeRows x⟩
  | .tax24359z1 x => ⟨"24359.1",donorBenefitRows x⟩

abbrev corporateGivingEventsRule := readPlan corporateGivingEventsPlan
theorem corporateGivingEvents_cases (k : String) (q : CorporateGivingEvent) (v : Judgments Effect) :
    resolve (corporateGivingEventsRule k) q = some v ↔ permits (corporateGivingEventsRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
