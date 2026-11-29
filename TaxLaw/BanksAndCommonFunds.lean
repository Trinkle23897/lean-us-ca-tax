import TaxLaw.PlanStatusAndUnrelatedTax
import TaxLaw.FinancialInstitutions
namespace TaxLaw.FiduciaryLaw
open Lean
open Financial (Charter)
inductive Capacity584 where
 | trustee | executor | administrator | guardian
 | custodian (substantiallySimilarUGMA similarFiduciaryDuties : Bool)
 | other
 deriving Repr, ToJson, FromJson

/-- The two findings for custodial accounts must have been
    made to the Secretary's satisfaction. If several banks
    contribute, they are all banks in the same §1504 group. -/
structure Pool where
  bank : Charter
  affiliatedOthersContribute : Bool
  withinAffiliationPeriodMemberTrusteeOrCotrustees : Bool
  exclusivelyCollectiveReinvestment : Bool
  capacities : List Capacity584
  conformsToFRBorOCC : Bool
  deriving Repr, ToJson, FromJson

def accepted584 : Capacity584 → Bool
 | .custodian state duties => state && duties
 | .other => false
 | _ => true
def collective584 (x : Pool) :=
   (!x.affiliatedOthersContribute || x.withinAffiliationPeriodMemberTrusteeOrCotrustees) &&
     x.exclusivelyCollectiveReinvestment && x.capacities.all accepted584
def common584 (x : Pool) := Financial.institution x.bank && collective584 x && x.conformsToFRBorOCC

def CommonFund (q : Pool) :=
    Financial.institution q.bank ∧
    (q.affiliatedOthersContribute → q.withinAffiliationPeriodMemberTrusteeOrCotrustees) ∧
    q.exclusivelyCollectiveReinvestment ∧
    (∀ c ∈ q.capacities, c ≠ .other ∧ ∀ a b, c=.custodian a b → a ∧ b) ∧ q.conformsToFRBorOCC

theorem collective_fiduciaries (q : Pool) (v : Bool) :
    some (common584 q)=some v ↔ (v ↔ CommonFund q) := by
  have h (c : Capacity584) : accepted584 c ↔
       c ≠ .other ∧ ∀ a b, c = .custodian a b → a ∧ b := by
    cases c <;> simp [accepted584]
  have hh : common584 q ↔ CommonFund q := by
    simp only [common584,collective584,CommonFund,Bool.and_eq_true,List.all_eq_true,h,and_assoc]
    cases q.affiliatedOthersContribute <;> simp
  cases v <;> simp [←hh]

/-- Check a return for one fund year. Only booleans enter the
    model. Identities and supporting documents are unnecessary. -/
structure FundReturn where
  operates : Pool
  trustCompany : Bool
  submittedForYearUnderPerjury : Bool
  allGrossItemsAndArticleDeductions : Bool
  eachEligibleEstateOrTrustIdentifiable : Bool
  eachProportionateAmount : Bool
  deriving Repr, ToJson, FromJson

inductive SwornStatus where | outside | incomplete | met
  deriving DecidableEq, Repr, ToJson

def return17677 (p : FundReturn) :=
  if !(common584 p.operates && p.trustCompany) then SwornStatus.outside
  else if p.submittedForYearUnderPerjury && p.allGrossItemsAndArticleDeductions &&
    p.eachEligibleEstateOrTrustIdentifiable && p.eachProportionateAmount then .met else .incomplete

def MustReport (x : FundReturn) := CommonFund x.operates ∧ x.trustCompany
def HasItems (x : FundReturn) :=
    x.submittedForYearUnderPerjury ∧ x.allGrossItemsAndArticleDeductions ∧
    x.eachEligibleEstateOrTrustIdentifiable ∧ x.eachProportionateAmount

theorem annual_fund_return (x : FundReturn) (v : SwornStatus) :
    some (return17677 x)=some v ↔
    (¬MustReport x ∧ v=.outside) ∨
    (MustReport x ∧ ((HasItems x ∧ v=.met) ∨ (¬HasItems x ∧ v=.incomplete))) := by
  have h := (collective_fiduciaries x.operates _).mp rfl
  simp [return17677,MustReport,HasItems,←h];grind

def pooledFund (agree : Bool) : Pool :=
  ⟨⟨false,true,true,true,true⟩,true,true,true,[.trustee,.custodian true agree],true⟩
def trustReport (listed : Bool) := FundReturn.mk (pooledFund true) true true true true listed
end TaxLaw.FiduciaryLaw
