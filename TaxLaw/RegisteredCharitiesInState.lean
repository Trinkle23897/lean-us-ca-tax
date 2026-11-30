import TaxLaw.CaliforniaTaxExemptUses

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive RegisteredNonprofit where
  | tax23701 (x : TaxLaw.EntityIncomeLaw.Application)
  | tax23702 (x : TaxLaw.EntityIncomeLaw.ConductingProfits)
  | tax23703 (x : TaxLaw.EntityIncomeLaw.AGAction)
  | tax23703z5 (x : TaxLaw.EntityIncomeLaw.Designations)
  | tax23703z7 (x : TaxLaw.EntityIncomeLaw.ConsumerAdvice)
  | tax23704 (x : TaxLaw.EntityIncomeLaw.CentralServices)
  | tax23704z4 (x : TaxLaw.EntityIncomeLaw.Nursery)
  | tax23704z5 (x : TaxLaw.EntityIncomeLaw.ElectoralPeriod × TaxLaw.TaxExempt.Years)
  | tax23704z6 (x : TaxLaw.EntityIncomeLaw.LobbyLoss)
  | tax23705 (x : TaxLaw.EntityIncomeLaw.BenefitPlan)
  | tax23740 (x : TaxLaw.EntityIncomeLaw.JointAdvocacy)
  deriving Repr, FromJson, ToJson

def nonprofitUseAndRecognitionPlan : RegisteredNonprofit → Plan Effect
  | .tax23701 x => ⟨"23701",stateExemptionRows x⟩
  | .tax23702 x => ⟨"23702",profitAsOnlyClaim x⟩
  | .tax23703 x => ⟨"23703",registrationCure x⟩
  | .tax23703z5 x => ⟨"23703.5",federalOrdersAtState x⟩
  | .tax23703z7 x => ⟨"23703.7",creditAdviceHere x⟩
  | .tax23704 x => ⟨"23704",serviceOfHospitals x⟩
  | .tax23704z4 x => ⟨"23704.4",nurseryStatus x⟩
  | .tax23704z5 x => ⟨"23704.5",charityAdvocacy x⟩
  | .tax23704z6 x => ⟨"23704.6",lostCharityStatus x⟩
  | .tax23705 x => ⟨"23705",welfareBenefitsPlan x⟩
  | .tax23740 x => ⟨"23740",exemptAdvocacyLevy x⟩

abbrev nonprofitUseAndRecognitionRule := readPlan nonprofitUseAndRecognitionPlan
theorem nonprofitUseAndRecognition_cases (k : String) (q : RegisteredNonprofit) (v : Judgments Effect) :
    resolve (nonprofitUseAndRecognitionRule k) q = some v ↔ permits (nonprofitUseAndRecognitionRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
