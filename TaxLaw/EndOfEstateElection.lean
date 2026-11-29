import TaxLaw.JoiningAnEstate
namespace TaxLaw.FiduciaryLaw
open Lean
open California (Date)
open TrustIncome (chronological statutory cutoff electionLive)

/-- The determination is the date selected under Reg. §1.645-1(f)(2).
    If 706 is required, none means a determination is still pending
    as of the test day, not a missing record. Eligibility and election
    status reflect any intervening executor appointment. -/
abbrev Window := TrustIncome.RelatedEstate
abbrev Endpoints := TrustIncome.Cutoff

def estateWindow (x : Window) : Option Endpoints :=
  if chronological x then
    some ⟨(statutory x).map Date.stamp,cutoff x,x.fullyDistributed.map Date.stamp,electionLive x⟩
  else none

def InElectionPeriod (x : Window) (v : Endpoints) :=
  chronological x ∧ v.statutoryStamp=(statutory x).map Date.stamp ∧
  v.regulatoryStamp=v.statutoryStamp.map (fun d => max (ISO.afterMonths x.death 24).stamp d) ∧
  v.distributionStamp=x.fullyDistributed.map Date.stamp ∧
  (v.treatedAsEstate ↔ x.atDeath676OwnedDirectly ∧ x.timelyBothOrSoleTrustee8855 ∧
      x.death.stamp ≤ x.day.stamp ∧
      (∀ d, v.regulatoryStamp=some d → x.day.stamp < d) ∧
      (∀ d, v.distributionStamp=some d → x.day.stamp ≤ d))

theorem later_date_but_earlier_distribution (x : Window) (v : Endpoints) :
    estateWindow x=some v ↔ InElectionPeriod x v := by
  have endDate : cutoff x =
      ((statutory x).map Date.stamp).map (fun d => max (ISO.afterMonths x.death 24).stamp d) := by
    unfold cutoff; cases statutory x <;> rfl
  have live : electionLive x ↔ x.atDeath676OwnedDirectly ∧ x.timelyBothOrSoleTrustee8855 ∧
      x.death.stamp ≤ x.day.stamp ∧
      (∀ d, cutoff x=some d → x.day.stamp < d) ∧
      (∀ d, x.fullyDistributed.map Date.stamp=some d → x.day.stamp ≤ d) := by
    cases a : cutoff x <;> cases b : x.fullyDistributed <;> simp [electionLive,a,b,and_assoc]
  unfold estateWindow InElectionPeriod
  by_cases ok : chronological x
  · rcases v with ⟨a,b,c,flag⟩
    simp only [ok,ite_true,Option.some.injEq,TrustIncome.Cutoff.mk.injEq,true_and]
    constructor
    · rintro ⟨rfl,rfl,rfl,rfl⟩
      exact ⟨rfl,endDate,rfl,live⟩
    · rintro ⟨rfl,h,rfl,on⟩
      rw [←endDate] at h
      subst b
      exact ⟨rfl,rfl,rfl,Bool.eq_iff_iff.mpr (live.trans on.symm)⟩
  · simp [ok]

theorem information_on_1041 (x : Window) (y : x.day.valid2025) :
    (TrustIncome.examine x).toOption = estateWindow x := by
  cases h : chronological x <;> simp [TrustIncome.examine,h,y,estateWindow,Except.toOption,pure,Except.pure]
  rfl

def exampleTwo (day : Nat) : Window :=
  ⟨true,true,true,⟨2002,10,20⟩,some ⟨2005,9,15⟩,none,⟨2006,3,day⟩⟩

theorem regulatory_example_two :
    estateWindow (exampleTwo 14)=some ⟨some 20060315,some 20060315,none,true⟩ ∧
    estateWindow (exampleTwo 15)=some ⟨some 20060315,some 20060315,none,false⟩ := by decide +kernel
end TaxLaw.FiduciaryLaw
