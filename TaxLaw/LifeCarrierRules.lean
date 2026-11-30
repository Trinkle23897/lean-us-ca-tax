import TaxLaw.ExpandedLifeReturn

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive LifeCarrierQuestions where
  | levy801 (x : DomesticLifeYear)
  | gross803 (x : GrossLifePremiums × Insurers.LifeBook)
  | deduct804 (x : DomesticLifeYear)
  | special805 (x : DomesticLifeYear)
  | holder808 (x : HolderDividend)
  | method811 (x : AnnualLifeMethod)
  | split812 (x : Nat)
  | carrier816 (x : InsurerStatus)
  deriving Repr, FromJson, ToJson

def lifeCarrierPlan : LifeCarrierQuestions → Plan Effect
  | .levy801 x => ⟨"US:801",lifeBaseRows x⟩
  | .gross803 x => ⟨"US:803",grossLifeRows x⟩
  | .deduct804 x => ⟨"US:804",lifeReferralRows x⟩
  | .special805 x => ⟨"US:805",lifeCostRows x⟩
  | .holder808 x => ⟨"US:808",holderDividendRows x⟩
  | .method811 x => ⟨"US:811",lifeAccountRows x⟩
  | .split812 x => ⟨"US:812",companyShareRows x⟩
  | .carrier816 x => ⟨"US:816",classificationRows x⟩

abbrev lifeCarrierRule := readPlan lifeCarrierPlan
theorem lifeCarrier_cases (k : String) (q : LifeCarrierQuestions) (v : Judgments Effect) :
    resolve (lifeCarrierRule k) q = some v ↔ permits (lifeCarrierRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
