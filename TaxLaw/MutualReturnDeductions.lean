import TaxLaw.RedemptionOfDebt
import TaxLaw.Patronage
import TaxLaw.CorporateRestrictions
namespace TaxLaw.CompanyGroupLaw
open Lean
open California (Date)
open Overhead (Organization organization capped)
open Patron (Entity)
deriving instance Repr,ToJson,FromJson for Organization,Entity

/-- Amount of member income includes educational institutes and
    trade shows; costs include prior year's unabsorbed amounts. -/
def memberCosts (x : Organization) :=
   if capped x then some (organization x) else none

def subjectClub (x : Organization) :=
   x.memberServicesPrimaryAndTaxable ∧ ¬x.subjectToSubchapterHOrL ∧
     ¬x.special456BeforeOctober91969OrAffiliate ∧ ¬x.fullYearExchangeOrMarket ∧
     ¬x.primaryNewsGatheringAndDistributionToMembers
   deriving Decidable

theorem current_or_deferred (x : Organization) (v : Option (Nat × Nat × String)) :
    some (memberCosts x)=some v ↔
    (¬subjectClub x ∧ v=none) ∨ (subjectClub x ∧ ∃ m n,
       v=some (m,n,"denySections243And245") ∧
       m+n=x.memberCosts+x.previouslyDeferred ∧ m≤x.memberIncome ∧ (n=0 ∨ m=x.memberIncome)) := by
   have on : capped x ↔ subjectClub x := by simp [capped,subjectClub,and_assoc]
   by_cases h : subjectClub x
   · simp only [memberCosts,on,h,↓reduceIte,Option.some.injEq,not_true_eq_false,
        false_and,false_or,true_and,organization]
     constructor
     · intro k; refine ⟨_,_,k.symm,?_⟩;omega
     · rintro ⟨m,n,rfl,w,t,rest⟩
       have e : min x.memberIncome (x.memberCosts+x.previouslyDeferred)=m := by omega
       rw [e,show x.memberCosts+x.previouslyDeferred-x.memberIncome=n by omega]
   · simp [memberCosts,on,h,eq_comm]

/-- Flags for Subchapter T, §1381(b)'s specific §11 instruction,
    and the load-loss cross-reference. -/
def cooperativeUse (x : Entity) := (Patron.federal x,x.farm521,x.ruralElectricOrTelephone)

theorem farm_route_and_exceptions (x : Entity) (v : Bool × Bool × Bool) :
   some (cooperativeUse x)=some v ↔
   (v.1 ↔ x.farm521 ∨ (x.cooperativeCorporation ∧
      ¬(x.otherExempt ∨ x.mutualSavingsOrInsurance ∨ x.ruralElectricOrTelephone))) ∧
   v.2.1=x.farm521 ∧ v.2.2=x.ruralElectricOrTelephone := by
   rcases v with ⟨a,b,c⟩
   simp [cooperativeUse,Patron.federal];grind

structure Savings where
   chapterTwoMutualSavingsBank : Bool
   taxYear : Nat
   nonProprietaryInterestPaid : Nat
   /-- Cent-years of balance. Undisputed member interest at least
       as large as the certified amount. -/
   proprietaryMemberBalance : Nat
   proprietaryInterestPaid : Nat
   priorCalendarCaliforniaRateBps : Nat
   determinedCertifiedOn : Date
   deriving Repr,ToJson,FromJson

def goingInterest (x : Savings) := (x.proprietaryMemberBalance*x.priorCalendarCaliforniaRateBps+5000)/10000

def savingsAmount (x : Savings) : Option (Option (Nat × Bool)) :=
    if !x.chapterTwoMutualSavingsBank then some none else
    if !x.determinedCertifiedOn.valid || x.taxYear != x.determinedCertifiedOn.year ||
     x.proprietaryInterestPaid<goingInterest x then none else
    some (some (x.nonProprietaryInterestPaid+goingInterest x,decide (x.determinedCertifiedOn.stamp≤x.taxYear*10000+301)))

theorem going_rate_and_deadline (x : Savings) (v : Option (Nat × Bool)) :
    savingsAmount x=some v ↔
     (¬x.chapterTwoMutualSavingsBank ∧ v=none) ∨
     (x.chapterTwoMutualSavingsBank ∧ x.determinedCertifiedOn.valid ∧
       x.determinedCertifiedOn.year=x.taxYear ∧ goingInterest x≤x.proprietaryInterestPaid ∧
       v=some (goingInterest x+x.nonProprietaryInterestPaid,
           decide (x.determinedCertifiedOn.month*100+x.determinedCertifiedOn.day≤301))) := by
    have when (e : x.determinedCertifiedOn.year=x.taxYear) :
          (x.determinedCertifiedOn.stamp≤x.taxYear*10000+301) =
          (x.determinedCertifiedOn.month*100+x.determinedCertifiedOn.day≤301) := by
         simp only [Date.stamp,e,propext_iff];omega
    by_cases y : x.determinedCertifiedOn.year=x.taxYear
    · simp [savingsAmount,y,when y,Nat.add_comm (goingInterest x)];grind
    · simp [savingsAmount,y,Ne.symm y];grind

structure MutualShare where
    buildingAndLoan : Bool
    federalSavingsAndLoan : Bool
    mutualOrganizationAndOperationAtLeastInPart : Bool
    withdrawable : Bool
    paidCreditedOrApportioned : Nat
    deriving Repr,ToJson,FromJson

def shareReturn (b : MutualShare) :=
    if (b.buildingAndLoan || b.federalSavingsAndLoan) && b.mutualOrganizationAndOperationAtLeastInPart &&
     b.withdrawable then b.paidCreditedOrApportioned else 0

theorem share_deduction (b : MutualShare) (v : Nat) :
    some (shareReturn b)=some v ↔ v=(if b.withdrawable ∧ b.mutualOrganizationAndOperationAtLeastInPart ∧
       (b.buildingAndLoan ∨ b.federalSavingsAndLoan) then b.paidCreditedOrApportioned else 0) := by
    simp [shareReturn];grind
end TaxLaw.CompanyGroupLaw
