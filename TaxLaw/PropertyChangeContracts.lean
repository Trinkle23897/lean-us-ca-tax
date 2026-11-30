import TaxLaw.AdministrationByYear
import TaxLaw.StateResidentialTransfers

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive WhichLocalTransfer where
  | tax18415 (x : ArticleDate)
  | tax18417 (x : String × Bool)
  | tax24941z5 (x : TaxLaw.Disposition.Transition)
  | tax24942 (x : TaxLaw.Disposition.OwnStock × Bool)
  | tax24943 (x : OrdinaryTaking)
  | tax24944 (x : TaxLaw.Disposition.MoneyEvent)
  | tax24945 (x : ReplacementNotice)
  | tax24947 (x : CostOfReplacement)
  | tax24949z1 (x : TaxLaw.Disposition.Weather)
  | tax24949z2 (x : (TaxLaw.Disposition.Conversion × TaxLaw.Disposition.Bought) × TaxLaw.Disposition.Display)
  | tax24949z5 (x : DisasterAndGovernmentPurchase)
  | tax24952 (x : TaxLaw.Disposition.Repossession)
  | tax18032 (x : TaxLaw.Disposition.Tracking)
  | tax24953 (x : TaxLaw.Disposition.Tracking)
  | tax18041z5 (x : AffordabilitySale)
  | tax24955 (x : AffordabilitySale)
  deriving Repr, FromJson, ToJson

def replacementInCaliforniaPlan : WhichLocalTransfer → Plan Effect
  | .tax18415 x => ⟨"18415",procedureAmendment x⟩
  | .tax18417 x => ⟨"18417",relatedToPart10_2 x⟩
  | .tax24941z5 x => ⟨"24941.5",corporateRealOnly x⟩
  | .tax24942 x => ⟨"24942",companyIssuesShares x⟩
  | .tax24943 x => ⟨"24943",inKindAndOldTerms x⟩
  | .tax24944 x => ⟨"24944",replacementCostHere x⟩
  | .tax24945 x => ⟨"24945",assessmentAfterConversion x⟩
  | .tax24947 x => ⟨"24947",conversionBasisRows x⟩
  | .tax24949z1 x => ⟨"24949.1",weatherSalesRows x⟩
  | .tax24949z2 x => ⟨"24949.2",propertyTakenRows x⟩
  | .tax24949z5 x => ⟨"24949.5",specialConversionRows x⟩
  | .tax24952 x => ⟨"24952",takeBackRows x⟩
  | .tax18032 x => ⟨"18032",outsideStateStatement x⟩
  | .tax24953 x => ⟨"24953",outsideStateStatement x⟩
  | .tax18041z5 x => ⟨"18041.5",assistedProgramRows false x⟩
  | .tax24955 x => ⟨"24955",assistedProgramRows true x⟩

abbrev replacementInCaliforniaRule := readPlan replacementInCaliforniaPlan
theorem replacementInCalifornia_cases (k : String) (q : WhichLocalTransfer) (v : Judgments Effect) :
    resolve (replacementInCaliforniaRule k) q = some v ↔ permits (replacementInCaliforniaRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
