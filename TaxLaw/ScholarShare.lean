import TaxLaw.RelatedTransfers
namespace TaxLaw.ExclusionLaw
open Lean
-- Dollars allocated to full calendar years, in exact fifths.
-- Form 709 limits the 2025 election to $95,000. Compute only
-- this donor's transfer to one donee, not ultimate gift tax.
structure AnnualGift where
  contribution2025 : Nat
  validElectionAsTo : Nat
  yearOfDeath : Option Nat
  deriving Repr,ToJson,FromJson
def allocateGift (x : AnnualGift) : Option (Nat × Nat × Nat) :=
 let n:=x.validElectionAsTo
 if n>x.contribution2025 || n>95000 || (n>0 && x.contribution2025≤19000) ||
    x.yearOfDeath.any (·<2025) then none else
 let estateYears:=2029-x.yearOfDeath.getD 2029
 some (5*(x.contribution2025-n)+n,n,estateYears*n)
theorem gift_fifths (x : AnnualGift) (v : Nat × Nat × Nat) :
 allocateGift x=some v ↔
 x.validElectionAsTo≤min x.contribution2025 95000 ∧ (x.contribution2025≤19000 → x.validElectionAsTo=0) ∧
 (∀ d, x.yearOfDeath=some d → d≥2025) ∧
 v.2.1=x.validElectionAsTo ∧ v.1+4*v.2.1=5*x.contribution2025 ∧
 v.2.2=(2029-x.yearOfDeath.getD 2029)*v.2.1 := by
 rcases v with ⟨a,b,c⟩
 cases h : x.yearOfDeath <;> simp [allocateGift,h] <;> grind

-- One participant and one beneficiary per certified Education
-- Code §69980 grouping. Include in-kind benefits. Federal 1997
-- family wording is a separate input from today's §529(e)(2).
structure ScholarAccount where
 year : Nat
 terms69980AndCloseOfCalendarYearAggregation : Bool
 participantUndistributedIncome : Nat
 contributionForBeneficiary : Nat
 entityOrStateAgencyOwnerEmployeeOrDesignatedBenefit : Nat
 ownerOrEmployeeContributionYear : Nat
 distributionsIncludingFurnishedBenefits : List Nat
 eligibleTransfersWithin60DaysToOtherFamilyBeneficiary1997 : Nat
 onlyDesignationChangedToFamily1997 : Bool
 deriving Repr,ToJson,FromJson

inductive ScholarEffects where
 | before1998
 | historical (participantExcludes beneficiaryExcludes ownerIncludes amountSubjectTo72 : Nat)
     (noDeemedDistributionOnChange : Bool)
 | apply529cAndEWithCAOverrides
 deriving Repr,DecidableEq,ToJson

def earlierScholar (x : ScholarAccount) : Option ScholarEffects :=
 let transferred:=x.eligibleTransfersWithin60DaysToOtherFamilyBeneficiary1997
 let total:=x.distributionsIncludingFurnishedBenefits.sum
 if !x.terms69980AndCloseOfCalendarYearAggregation || total<transferred then none
 else if x.year<1998 then some .before1998
 else if x.year≥2002 then some .apply529cAndEWithCAOverrides
 else some (.historical x.participantUndistributedIncome x.contributionForBeneficiary
    (if x.ownerOrEmployeeContributionYear=x.year then x.entityOrStateAgencyOwnerEmployeeOrDesignatedBenefit else 0)
    (total-transferred) x.onlyDesignationChangedToFamily1997)
theorem old_scholar (x : ScholarAccount) (v : ScholarEffects) :
 earlierScholar x=some v ↔
 x.terms69980AndCloseOfCalendarYearAggregation ∧
 x.eligibleTransfersWithin60DaysToOtherFamilyBeneficiary1997≤x.distributionsIncludingFurnishedBenefits.sum ∧
 match v with
 | .before1998 => x.year<1998
 | .apply529cAndEWithCAOverrides => x.year>2001
 | .historical p b a d c => 1998≤x.year ∧ x.year≤2001 ∧
   p=x.participantUndistributedIncome ∧ b=x.contributionForBeneficiary ∧
   a=(if x.year=x.ownerOrEmployeeContributionYear then x.entityOrStateAgencyOwnerEmployeeOrDesignatedBenefit else 0) ∧
   d+x.eligibleTransfersWithin60DaysToOtherFamilyBeneficiary1997=x.distributionsIncludingFurnishedBenefits.sum ∧
   c=x.onlyDesignationChangedToFamily1997 := by
 cases v <;> simp [earlierScholar] <;> grind
def earlierCollege (y : Nat) : ScholarAccount :=
 ⟨y,true,1600,16000,3300,y,[1600,2400],3000,false⟩

def exemptFund (isTrustAndIncome : Bool × Nat) := if isTrustAndIncome.1 then isTrustAndIncome.2 else 0
theorem instrumentality (p : Bool × Nat) (v : Nat) :
 some (exemptFund p)=some v ↔ (p.1 → v=p.2) ∧ (¬p.1 → v=0) := by
 simp [exemptFund]; grind
end TaxLaw.ExclusionLaw
