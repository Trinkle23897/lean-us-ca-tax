import TaxLaw.DesignatedByIssuer
namespace TaxLaw.BondLaw
open Lean
structure Borrower where
 stateOrSubdivision : Bool
 described501c3Exempt501a : Bool
 separatelyForThisBorrowerAsIssuer : Designation
 deriving Repr,FromJson,ToJson
structure Conduit where
 unified : Designation
 directOrIndirectComposite : Bool
 alsoPooledOrOtherConduit : Bool
 separateLots : List Designation
 allFinancingLoansTo : List Borrower
 classificationAndAmountsVerified : Bool
 deriving Repr,FromJson,ToJson
def qualifiedPortions (x : Conduit) :=
 (x.directOrIndirectComposite || x.alsoPooledOrOtherConduit) && reliefYears x.unified.issued.year &&
 !x.allFinancingLoansTo.isEmpty &&
 x.allFinancingLoansTo.all fun b=>b.stateOrSubdivision || b.described501c3Exempt501a
def perBorrower (x : Conduit) :=
 x.allFinancingLoansTo.all fun b=>bankEligible b.separatelyForThisBorrowerAsIssuer
def testLots (x : Conduit) : Option Bool :=
 if !x.classificationAndAmountsVerified then none
 else if qualifiedPortions x then some (perBorrower x)
 else if x.directOrIndirectComposite && x.separateLots.isEmpty then none
 else some (bankEligible x.unified && (!x.directOrIndirectComposite || x.separateLots.all bankEligible))
theorem each_portion (x : Conduit) (v : Bool) :
 testLots x=some v ↔ x.classificationAndAmountsVerified ∧
 (if qualifiedPortions x then (v ↔ ∀ b∈x.allFinancingLoansTo,bankEligible b.separatelyForThisBorrowerAsIssuer)
  else (x.directOrIndirectComposite → x.separateLots≠[]) ∧
  (v ↔ bankEligible x.unified ∧ (x.directOrIndirectComposite → ∀ d∈x.separateLots,bankEligible d))) := by
 simp [testLots,perBorrower];grind
-- Constant basis for one measurement. For varying holdings use
-- the statutory average of net bases after each tracing adjustment.
structure MeasuredBasis where
 whollyExemptOrHolderYearRICExemptDistribution : Bool
 dateAcquired : Nat
 originalIssueYearThroughRefundChain : Nat
 qualified265b3 : Bool
 basis1016 : Nat
 principalDisallowedUnder265a : Nat
 deriving Repr,FromJson,ToJson
def treatedDate (x : MeasuredBasis) :=
 if x.qualified265b3 then min x.dateAcquired 19860807 else x.dateAcquired
def tracedBasis (x : MeasuredBasis) :=
 if x.whollyExemptOrHolderYearRICExemptDistribution then x.basis1016-x.principalDisallowedUnder265a else x.basis1016
-- Denominator basis for §265(b), ordinary post-cutoff,
-- post-cutoff with a 2009-10 original issue, and eligibility
-- in the earlier window before the special two-percent transfer.
def measured (x : MeasuredBasis) :=
 let n:=tracedBasis x
 let regular:=x.whollyExemptOrHolderYearRICExemptDistribution && treatedDate x>19860807
 let special:=reliefYears x.originalIssueYearThroughRefundChain
 (n,if regular && !special then n else 0,if regular && special then n else 0,
  x.whollyExemptOrHolderYearRICExemptDistribution && treatedDate x>19821231 && treatedDate x≤19860807)
theorem adjusted_before_ratio (x : MeasuredBasis) (v : Nat × Nat × Nat × Bool) :
 some (measured x)=some v ↔ v.1=tracedBasis x ∧
 (if x.whollyExemptOrHolderYearRICExemptDistribution ∧ x.dateAcquired≥19860808 ∧ ¬x.qualified265b3
  then (v.2.1,v.2.2.1)=if reliefYears x.originalIssueYearThroughRefundChain then (0,v.1) else (v.1,0)
  else v.2.1=0 ∧ v.2.2.1=0) ∧
 (v.2.2.2 ↔ x.whollyExemptOrHolderYearRICExemptDistribution ∧
 x.dateAcquired>19821231 ∧ (x.dateAcquired<19860808 ∨ x.qualified265b3)) := by
 rcases v with ⟨a,b,c,d⟩
 simp [measured,treatedDate,ExclusionLaw.sameAnswer d];grind
def poolPair (yr : Nat) : Conduit :=
 let s:Designation:= ⟨⟨yr,1,5⟩,true,false,false,true,20000000,20000000,false,20000000,none⟩
 ⟨{s with anticipatedExemptAfterGroupAndShares:=40000000,annualDesignatedIncludingCurrentExcludingAutomatic:=40000000,
          aggregateFaceOfIssue:=40000000},true,true,[s,s],[⟨true,false,s⟩,⟨true,false,s⟩],true⟩
end TaxLaw.BondLaw
