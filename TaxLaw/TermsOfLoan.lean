import TaxLaw.FirstFarm
namespace TaxLaw.BondLaw
open Lean
open Issue
-- Bond weights are issue prices. Asset weights are costs as of
-- the later of issue and actual or expected placement in service.
def averaged (x : General × Nat) := maturity x.1.issuePriceTerms (ages x.1 x.2)
theorem compared_without_rounding (x : General × Nat) (v : Bool) :
 some (averaged x)=some v ↔
 let assets:=if 100*x.1.financedLand≥25*x.2 then ⟨360,x.1.landLifeWeight⟩::x.1.nonLandAssetTerms else x.1.nonLandAssetTerms
 let bonds:=x.1.issuePriceTerms
 (v ↔ weights assets>0 ∧ weights bonds>0 ∧ 5*weighted bonds*weights assets≤6*weighted assets*weights bonds) := by
 have t:ages x.1 x.2=(if 100*x.1.financedLand≥25*x.2 then ⟨360,x.1.landLifeWeight⟩::x.1.nonLandAssetTerms else x.1.nonLandAssetTerms) := by
   simp [ages];grind
 simp [averaged,maturity,t,ExclusionLaw.sameAnswer v];grind
structure PooledTerm where
 charityAndIssuerElection : Bool
 net : Nat
 acquisitionLoanUse : Nat
 distinctOrganizationsAndGovernments : Nat
 loans : List (General × Nat)
 preIssueDemandSurvey : Nat
 lendable : Nat
 toEligibleWithinOneYear : Nat
 allExcessRedeemedAsapWithin18Months : Bool
 latestMonthsAfterOriginal : Nat
 deriving Repr,FromJson,ToJson
def byLoan (x : PooledTerm) :=
 x.charityAndIssuerElection && x.distinctOrganizationsAndGovernments≥2 &&
 percentAtLeast 95 x.acquisitionLoanUse x.net && !x.loans.isEmpty && x.loans.all averaged &&
 5*x.preIssueDemandSurvey>6*x.lendable && percentAtLeast 95 x.toEligibleWithinOneYear x.net &&
 (x.toEligibleWithinOneYear==x.net || x.allExcessRedeemedAsapWithin18Months) && x.latestMonthsAfterOriginal≤360
theorem each_new_loan (x : PooledTerm) (v : Bool) :
 some (byLoan x)=some v ↔ (v ↔
 x.charityAndIssuerElection ∧ x.distinctOrganizationsAndGovernments>1 ∧
 x.latestMonthsAfterOriginal≤360 ∧ 100*x.preIssueDemandSurvey>120*x.lendable ∧
 percentAtLeast 95 x.acquisitionLoanUse x.net ∧ x.loans≠[] ∧ (∀ l∈x.loans, averaged l) ∧
 percentAtLeast 95 x.toEligibleWithinOneYear x.net ∧
 (x.toEligibleWithinOneYear≠x.net → x.allExcessRedeemedAsapWithin18Months)) := by
 simp [byLoan,ExclusionLaw.sameAnswer v];grind
structure HospitalTerm where
 net : Nat
 fha242OrThenSimilarInsured : Nat
 approvedMonths : Nat
 maximumDebenturesMonths : Nat
 facilitiesAtLaterDate : List Issue.Term
 deriving Repr,FromJson,ToJson
def insurance (x : HospitalTerm) :=
 percentAtLeast 95 x.fha242OrThenSimilarInsured x.net && weights x.facilitiesAtLaterDate>0 &&
 !maturity [⟨x.approvedMonths+x.maximumDebenturesMonths,1⟩] x.facilitiesAtLaterDate
theorem combined_fha_term (x : HospitalTerm) (v : Bool) :
 some (insurance x)=some v ↔
 (v ↔ percentAtLeast 95 x.fha242OrThenSimilarInsured x.net ∧ weights x.facilitiesAtLaterDate>0 ∧
   5*(x.approvedMonths+x.maximumDebenturesMonths)*weights x.facilitiesAtLaterDate>6*weighted x.facilitiesAtLaterDate) := by
 simp [insurance,maturity,weighted,weights,ExclusionLaw.sameAnswer v];grind
def poolTerms (demand : Nat) : PooledTerm :=
 let e:=((rent 0).general,10000000)
 ⟨true,20000000,19000000,2,[e,e],demand,20000000,19500000,true,360⟩
end TaxLaw.BondLaw
