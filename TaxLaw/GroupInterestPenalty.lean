import TaxLaw.InsurerElections
namespace TaxLaw.BondLaw
open Lean
open EnterpriseLaw (reported)
structure Marketable where
 availableToGeneralPublic : Bool
 qualifiedNationalInvestmentGradeRating : Bool
 publicPrincipalInsurersHold : Nat
 noninsurerMembersPublicOutstanding : Nat
 deriving Repr,FromJson,ToJson
def qualifyingDebt (x : Marketable) :=
 x.availableToGeneralPublic && x.qualifiedNationalInvestmentGradeRating &&
 10*x.publicPrincipalInsurersHold<x.noninsurerMembersPublicOutstanding
theorem below_ten (x : Marketable) (v : Bool) :
 some (qualifyingDebt x)=some v ↔ (v ↔ x.qualifiedNationalInvestmentGradeRating ∧
   x.availableToGeneralPublic ∧ 100*x.publicPrincipalInsurersHold<10*x.noninsurerMembersPublicOutstanding) := by
 simp [qualifyingDebt,ExclusionLaw.sameAnswer v];grind
structure Counterparty where
 articleXIII28EvenIfOutsideState : Bool
 same25105Group : Bool
 wouldBeTaxableToInsurer : Bool
 deriving Repr,FromJson,ToJson
def affiliated (x : Counterparty) :=
 x.articleXIII28EvenIfOutsideState && x.same25105Group && x.wouldBeTaxableToInsurer
structure PropertyCharges where
 provider : Counterparty
 groupPropertyTransferredAtRealizedUnrecognizedGainIncluding24465 : Bool
 purchasedWithNoninsurerCapitalThroughAnyInsurer : Bool
 amount : Nat
 deriving Repr,FromJson,ToJson
def expenseToCarrier (x : PropertyCharges) :=
 if affiliated x.provider &&
 (x.groupPropertyTransferredAtRealizedUnrecognizedGainIncluding24465 || x.purchasedWithNoninsurerCapitalThroughAnyInsurer)
 then x.amount else 0
theorem property_paid_once (x : PropertyCharges) (v : Nat) :
 some (expenseToCarrier x)=some v ↔
 if x.provider.wouldBeTaxableToInsurer ∧ x.provider.same25105Group ∧ x.provider.articleXIII28EvenIfOutsideState ∧
  (x.purchasedWithNoninsurerCapitalThroughAnyInsurer ∨ x.groupPropertyTransferredAtRealizedUnrecognizedGainIncluding24465)
 then v=x.amount else v=0 := by simp [expenseToCarrier,affiliated];grind
-- A single homogeneous slice of interest within one year,
-- such that A and B either cover all of it or none of it.
structure AffiliateLoan where
 provider : Counterparty
 note : Marketable
 principalFromNoninsurerContributedCashIncludingIndirect : Bool
 noteContributedForInsurerStockByGroupNoninsurer : Bool
 withinFiveYearsAfterGroupAcquisitionDirectOrIndirect : Bool
 paidOrIncurred : Nat
 ratios : Insurers
 memberExposure? : Option Members
 deriving Repr,FromJson,ToJson
def fullDisallowance (x : AffiliateLoan) :=
 !qualifyingDebt x.note &&
 (x.principalFromNoninsurerContributedCashIncludingIndirect ||
 x.noteContributedForInsurerStockByGroupNoninsurer || x.withinFiveYearsAfterGroupAcquisitionDirectOrIndirect)
def ratiosReady (x : AffiliateLoan) := computed x.ratios && !x.memberExposure?.any (fun a=> !memberData a)
def deniedRatio (x : AffiliateLoan) := max (1-dividendWeight x.ratios) (affiliateShare x.memberExposure?)
def insurerCost (x : AffiliateLoan) :=
 if !affiliated x.provider then some (reported 0)
 else if fullDisallowance x then some (reported x.paidOrIncurred)
 else if ratiosReady x then some (reported (x.paidOrIncurred*deniedRatio x))
 else none
theorem largest_overlapping_bar (x : AffiliateLoan) (v : QMoney) :
 insurerCost x=some v ↔
 if affiliated x.provider then
  if fullDisallowance x then v=reported x.paidOrIncurred
  else ratiosReady x ∧
  (if 1-dividendWeight x.ratios≤affiliateShare x.memberExposure? then
    v=reported (x.paidOrIncurred*affiliateShare x.memberExposure?)
   else v=reported (x.paidOrIncurred*(1-dividendWeight x.ratios)))
 else v=reported 0 := by
 by_cases h:1-dividendWeight x.ratios≤affiliateShare x.memberExposure? <;>
   simp [insurerCost,deniedRatio,Rat.max_def,h] <;>grind
def groupLoan (held premium : Nat) : AffiliateLoan :=
 ⟨⟨true,true,true⟩,⟨true,true,held,10000000⟩,true,true,true,80000,onlyOne premium,some casualtyGroup⟩
theorem multiple_reasons_same_amount :
 insurerCost (groupLoan 1000000 35000)=some (80000,1) ∧
 insurerCost (groupLoan 999999 35000)=some (40000,1) ∧
 insurerCost (groupLoan 999999 70000)=some (16000,1) := by
 refine ⟨?_,?_,?_⟩ <;>decide +kernel
end TaxLaw.BondLaw
