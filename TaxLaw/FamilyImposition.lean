import TaxLaw.FamilyVersions
namespace TaxLaw.ParentLaw
open Lean
def SideRules (x : FamilyYear) (b : Bool) (r : Statement) : Prop :=
    (∃ t, Personal.calculate (returnInput x b) = .ok t ∧
        t.events.kin = some [expectedRoles x.family b] ∧ readBoth t = r.assessedTax) ∧
    Allocation x.family b r ∧ CorrectStatus x.family b r ∧
    IncomeRules x b r ∧ SeparateTables r ∧
    FederalCredits x b r ∧ StateCredits x b r ∧
    r.assessedTax.combined = r.assessedTax.us.net + r.assessedTax.ca.net
theorem reported_side (x : FamilyYear) (b : Bool) (y : ordinaryYear x) (t : Agrees x b) :
   SideRules x b (forSide x b) := by
   have m := rates_on_returns x b y
   exact ⟨t,each_claim x b (split_check x b y).2.1,m.1,amounts_on_forms x b,m.2,
          credits_in_1040 x b y,credits_in_540 x b y,rfl⟩
def OnTwoReturns (x : FamilyYear) (v : Report) :=
   let c := x.family
   let a := v.first.assessedTax.us
   let b := v.second.assessedTax.us
   SideRules x true v.first ∧ SideRules x false v.second ∧
   (v.firstIsCustodian ↔ 183 ≤ c.nightsWithFirst) ∧
   (v.validTransfer ↔ IsReleased (transferInput c)) ∧
   CommonMedical c (c.unrelatedSupport < c.first.childSupport+c.second.childSupport) ∧
   v.first.dependent ≠ v.second.dependent ∧ ¬(v.first.filing = .hoh ∧ v.second.filing = .hoh) ∧
   ¬(v.first.stateFamilyGround = .jointCustody ∧ v.second.stateFamilyGround = .jointCustody) ∧
   a.childOrOther+a.additionalChild+b.childOrOther+b.additionalChild ≤ 2200 ∧
   a.additionalChild+b.additionalChild ≤ 1700 ∧
   v.sumOfSeparateNetTaxes = a.net+v.first.assessedTax.ca.net+b.net+v.second.assessedTax.ca.net
theorem no_shared_tax_credit (x : FamilyYear) (v : Report) (accepted : twoParents x = .ok v) :
   OnTwoReturns x v := by
   have bounds := (separately_reported x v accepted).2
   obtain ⟨y,l,r,rfl⟩ := (reconciled x v).mp accepted
   exact ⟨reported_side x true y l,reported_side x false y r,
       by simp [pairedReport,livesWithFirst,residentChild,days],
       (release_grounds _ _).mp rfl,both_after_divorce _ (split_check x true y).2.1,bounds⟩
end TaxLaw.ParentLaw
