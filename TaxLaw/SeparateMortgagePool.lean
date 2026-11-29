import TaxLaw.BuildingAndLoanRatio
namespace TaxLaw.DefinitionLaw
open Lean
/-- Debt classes (including interests deemed debt to the extent
    prescribed by regulations) and their maturities must be identified
    before testing the entity or a particular portion. -/
structure PoolFacts where
 portionOnly : Bool
 isRemic : Bool
 wholeAssociation : Association19
 substantiallyAllDebt : Bool
 mortgagesIncludingInterests : Nat
 allDebtsIncludingInterests : Nat
 classesByEstablishedMaturities : List Nat
 paymentsRelatedIncludingUnderlyingTerms : Bool
 reitOrQualifiedSub : Bool
 regulationsAndClassificationsChecked : Bool
 deriving Repr,ToJson,FromJson
def deemedPool (p : PoolFacts) (building : Bool) : Conform.MortgagePool :=
 ⟨p.isRemic || building,p.substantiallyAllDebt,p.mortgagesIncludingInterests,p.allDebtsIncludingInterests,
  p.classesByEstablishedMaturities.eraseDups.length,p.paymentsRelatedIncludingUnderlyingTerms,
  p.reitOrQualifiedSub⟩
inductive Mortgage where
 | outside
 | separateCorporateNo1501 (portion shareholderAdjustments860Ed : Bool)
 deriving Repr,DecidableEq,ToJson
def corporatePool (p : PoolFacts) : Option Mortgage := do
 if !p.regulationsAndClassificationsChecked || p.allDebtsIncludingInterests<p.mortgagesIncludingInterests then none
 else
  let b ← qualifies19 p.wholeAssociation
  some (if Conform.pool (deemedPool p b) then .separateCorporateNo1501 p.portionOnly p.reitOrQualifiedSub else .outside)
def TaxablePool (p : PoolFacts) (b : Bool) :=
 ¬p.isRemic ∧ ¬b ∧ p.substantiallyAllDebt ∧ 100*p.mortgagesIncludingInterests>50*p.allDebtsIncludingInterests ∧
     2≤p.classesByEstablishedMaturities.eraseDups.length ∧ p.paymentsRelatedIncludingUnderlyingTerms
theorem loan_exclusion_even_for_portion (p : PoolFacts) (v : Mortgage) :
 corporatePool p=some v ↔ p.regulationsAndClassificationsChecked ∧
 p.mortgagesIncludingInterests≤p.allDebtsIncludingInterests ∧
 ∃ b, qualifies19 p.wholeAssociation=some b ∧
  ((TaxablePool p b ∧ v=.separateCorporateNo1501 p.portionOnly p.reitOrQualifiedSub) ∨
    (¬TaxablePool p b ∧ v=.outside)) := by
 have test (b : Bool) (fit : p.mortgagesIncludingInterests≤p.allDebtsIncludingInterests) :
    Conform.pool (deemedPool p b)=true ↔ TaxablePool p b := by
   simp [Conform.pool,deemedPool,TaxablePool,fit]; grind
 cases k:qualifies19 p.wholeAssociation <;>simp [corporatePool,k] <;>grind
def securitiesEx (remic : Nat) : PoolFacts :=
 ⟨true,false,oneLender remic,true,501,1000,[15,30],true,false,true⟩
theorem proportion_changes_legal_entity :
 corporatePool (securitiesEx 94999)=some (.separateCorporateNo1501 true false) ∧
 corporatePool (securitiesEx 95000)=some .outside ∧
 corporatePool {(securitiesEx 94999) with mortgagesIncludingInterests:=500}=some .outside :=
 by decide +kernel
end TaxLaw.DefinitionLaw
