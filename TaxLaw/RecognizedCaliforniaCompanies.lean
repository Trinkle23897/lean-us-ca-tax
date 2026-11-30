import TaxLaw.StateFranchiseStanding
import TaxLaw.CaliforniaExemptCategories
import TaxLaw.CivicOrganizationIncome

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive ExemptionOrStanding where
  | tax23305c (x : FilingOfRevivor)
  | tax23305e (x : Nat)
  | tax23701a (x : EntityIncomeLaw.Cooperative)
  | tax23701d (x : EntityIncomeLaw.Philanthropy)
  | tax23701f (x : Bool × Bool × TaxExempt.Prior)
  | tax23701h (x : EntityIncomeLaw.TitleHolder)
  | tax23701l (x : EntityIncomeLaw.DomesticSociety)
  | tax23701n (x : SupplementalTrust)
  | tax23701r (x : PoliticalDisbursements)
  | tax23701s (x : EmployeeBenefitTrust)
  | tax23701t (x : EntityIncomeLaw.HOA)
  | tax23701u (x : EntityIncomeLaw.Assistance)
  | tax23701v (x : Bool × Bool)
  | tax23701x (x : EntityIncomeLaw.TitleHolder)
  deriving Repr, FromJson, ToJson

def stateSpecialBodiesPlan : ExemptionOrStanding → Plan Effect
  | .tax23305c x => ⟨"23305c",correctedRevivorRows x⟩
  | .tax23305e x => ⟨"23305e",standingCostRows x⟩
  | .tax23701a x => ⟨"23701a",agriculturalExemptRows x⟩
  | .tax23701d x => ⟨"23701d",publicBenefitsRows x⟩
  | .tax23701f x => ⟨"23701f",welfareCategoryRows x⟩
  | .tax23701h x => ⟨"23701h",titleCompanyRows false x⟩
  | .tax23701l x => ⟨"23701l",fraternalCategoryRows x⟩
  | .tax23701n x => ⟨"23701n",supplementalCategoryRows x⟩
  | .tax23701r x => ⟨"23701r",exemptCivicRows x⟩
  | .tax23701s x => ⟨"23701s",issuedPensionTrustRows x⟩
  | .tax23701t x => ⟨"23701t",propertyOfMembersRows x⟩
  | .tax23701u x => ⟨"23701u",propertyAssistanceRows x⟩
  | .tax23701v x => ⟨"23701v",tenantConversionRows x⟩
  | .tax23701x x => ⟨"23701x",titleCompanyRows true x⟩

abbrev stateSpecialBodiesRule := readPlan stateSpecialBodiesPlan
theorem stateSpecialBodies_cases (k : String) (q : ExemptionOrStanding) (v : Judgments Effect) :
    resolve (stateSpecialBodiesRule k) q = some v ↔ permits (stateSpecialBodiesRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
