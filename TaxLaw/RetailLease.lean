import TaxLaw.PublicPayAndAward
import TaxLaw.DispositionBasis
import TaxLaw.InfrastructureReceipts
namespace TaxLaw.ProtectedLaw
open Lean
open Lender Disposition
deriving instance Repr,ToJson,FromJson for LeaseEnding,Buildout,Reconciled
deriving instance Repr,ToJson,DecidableEq for Allowance
def rentPortion (x : LeaseEnding) :=
 if x.realLessorAtTermination && x.ofWhichRent≤x.attributableToLesseeImprovements
 then some (lessorExclusion x) else none
theorem only_nonrent (x : LeaseEnding) (v : Nat) :
 rentPortion x=some v ↔ x.realLessorAtTermination ∧ v+x.ofWhichRent=x.attributableToLesseeImprovements := by
 simp [rentPortion,lessorExclusion];grind
structure EachPortion where
 originalBasis : Nat
 adjustedBasis : Nat
 amountExcludibleUnder109Or24309 : Nat
 caProperAdjustmentForPre1942InclusionNotYetTaken : Nat
 deriving Repr,ToJson,FromJson
def leaseBasis (ca : Bool) (x : EachPortion) :=
 let a:=if ca then x.caProperAdjustmentForPre1942InclusionNotYetTaken else 0
 (x.originalBasis+a,x.adjustedBasis+a)
theorem no_step_up (ca : Bool) (x : EachPortion) (v : Nat × Nat) :
 some (leaseBasis ca x)=some v ↔ ∀ n, leaseBasis ca {x with amountExcludibleUnder109Or24309:=n} = v := by
 simp [leaseBasis]
-- Non-overlapping successive periods of this nonresidential retail
-- space. Last field only related same/similar-property service
-- arrangements that are not a state occupancy, use or lease term.
structure Term where
 baseMonths : Nat
 relatedSubstantiallySimilarSuccessiveLeaseMonths : Nat
 renewalNotFMVAtRenewalMonths : Nat
 realPropertyFMVAtRenewalMonths : Nat
 additionalRelatedServiceTimeFederalMonths : Nat
 deriving Repr,ToJson,FromJson
def term110 (ca : Bool) (x : Term) :=
 x.baseMonths+x.relatedSubstantiallySimilarSuccessiveLeaseMonths+x.renewalNotFMVAtRenewalMonths+
 (if ca then 0 else x.additionalRelatedServiceTimeFederalMonths)
theorem different_terms (ca : Bool) (x : Term) (v : Nat) :
 some (term110 ca x)=some v ↔ v=x.renewalNotFMVAtRenewalMonths+x.baseMonths+
   x.relatedSubstantiallySimilarSuccessiveLeaseMonths+(if ca then 0 else x.additionalRelatedServiceTimeFederalMonths) := by
 simp [term110];omega

def cashOrReduction (ca : Bool) (x : Buildout) :=
 if lease ca x then some (allowance ca x) else none
theorem retail_buildout (ca : Bool) (x : Buildout) (v : Allowance) :
 cashOrReduction ca x=some v ↔
 (let n:=if ca then x.stateTermMonths24349 else x.federalTermMonths168
  n≥1 ∧ n≤15*12) ∧ x.inRetailSpaceServingGeneralPublic ∧ x.fromLessorForBusinessNonresidentialWork ∧
 x.revertsAtTermination ∧ v.exempt=min x.qualifyingSpent x.amountOrRentReduction ∧
 (v.nonresidentialLessorProperty ↔ v.exempt>0) ∧ v.lesseeAndLessorReport ∧
 v.depreciationRule=(if ca then "CA:24349(e)(2)" else "US:168(i)(8)(B)") := by
 cases v
 simp [cashOrReduction,lease,allowance];grind
def shoppingLease (months : Nat) : Term := ⟨144,24,12,24,months⟩
def improving (months : Nat) : Buildout :=
 let t:=shoppingLease months
 ⟨term110 false t,term110 true t,true,true,true,110000,85000⟩

def receipts24301 (x : Reconciled) :=
 if x.provisionOfArticle2AndAmountVerified && x.exemptPortion≤x.receipt then some (remaining x) else none
theorem exclusion_once (x : Reconciled) (v : Nat) :
 receipts24301 x=some v ↔ x.provisionOfArticle2AndAmountVerified ∧ x.exemptPortion+v=x.receipt := by
 simp [receipts24301,remaining];grind
theorem to_article2 (x : Buildout) (a : Allowance) (h : cashOrReduction true x=some a) :
 receipts24301 ⟨true,x.amountOrRentReduction,a.exempt⟩=some (x.amountOrRentReduction-x.qualifyingSpent) := by
 have m:=(retail_buildout _ _ _).mp h
 rw [exclusion_once];simp;grind
end TaxLaw.ProtectedLaw
