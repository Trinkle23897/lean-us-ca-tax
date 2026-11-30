import TaxLaw.PairIncome
namespace TaxLaw.CompanyGroupLaw
open Lean
open Elections (Holding Group affiliatedShares affiliated mayJoin filesGroup)
open Markets (Fraction)

/-- Direct interests are measured after the adjustments authorized by §1504(a)(5).
    An excluded class contributes neither votes nor value to the test. -/
structure ClassLot where
  votes : Fraction
  worth : Fraction
  noVotingEntitlement : Bool
  limitedPreferredNoMaterialGrowth : Bool
  liquidationAndRedemptionWithinIssueAndPremium : Bool
  convertible : Bool
  deriving Repr,ToJson,FromJson

def ignoredClass (x : ClassLot) :=
  Elections.excludedPreferred x.noVotingEntitlement x.limitedPreferredNoMaterialGrowth
    x.liquidationAndRedemptionWithinIssueAndPremium (!x.convertible)

def quantities (xs : List ClassLot) (f : ClassLot → Fraction) : Fraction :=
   ⟨(xs.map (fun x => (f x).owned)).sum, (xs.map (fun x => (f x).total)).sum⟩

def sharesHeld (xs : List ClassLot) : Holding :=
  let eligible := xs.filter (fun x => !ignoredClass x)
  ⟨quantities eligible ClassLot.votes,quantities eligible ClassLot.worth⟩

def validLot (x : ClassLot) :=
   x.votes.owned≤x.votes.total && x.worth.owned≤x.worth.total &&
   (!x.noVotingEntitlement || x.votes.total==0)

def sharesOK (h : Holding) := h.votes.valid && h.value.valid

def dualTest (xs : List ClassLot) : Option Bool :=
   let h := sharesHeld xs
   if xs.all validLot && sharesOK h then some (affiliatedShares h) else none

def Enough (f : Fraction) : Prop := 0<f.total ∧ f.owned≤f.total ∧ 4*f.total≤5*f.owned

theorem simultaneous_tests (xs : List ClassLot) (v : Bool) :
   dualTest xs=some v ↔ (∀ c ∈ xs, validLot c) ∧ sharesOK (sharesHeld xs) ∧
    (v ↔ Enough (sharesHeld xs).votes ∧ Enough (sharesHeld xs).value) := by
  simp [dualTest]
  rw [Bool.eq_iff_iff (b:=v)]
  simp [Enough,affiliatedShares,Elections.eighty,Fraction.valid,and_assoc,iff_comm]

theorem excluded_capital (x : ClassLot) (xs : List ClassLot) :
   (ignoredClass x ↔ x.noVotingEntitlement ∧ x.limitedPreferredNoMaterialGrowth ∧
    x.liquidationAndRedemptionWithinIssueAndPremium ∧ ¬x.convertible) ∧
   (ignoredClass x → sharesHeld (x::xs)=sharesHeld xs) := by
  refine ⟨by simp [ignoredClass,Elections.excludedPreferred,and_assoc],?_⟩
  intro h; simp [sharesHeld,h]

def linkCheck (a : Group) :=
  if (a.firstDirectLink::a.others).all sharesOK then
    some (affiliated a,mayJoin a,filesGroup a) else none

theorem affiliation_and_reentry (a : Group) (v : Bool × Bool × Bool) :
   linkCheck a=some v ↔
      (∀ q ∈ a.firstDirectLink::a.others, sharesOK q) ∧
      (v.1 ↔ a.allIncludible ∧ ∀ q ∈ a.firstDirectLink::a.others, Enough q.votes ∧ Enough q.value) ∧
      (v.2.1 ↔ v.1 ∧ (a.secretaryReentryWaiver ∨
         ∀ j, a.returningSameParentMonthAfterExitYear=some j → 61≤j)) ∧
      (v.2.2 ↔ v.2.1 ∧ a.everyMemberConsentsIncludingFormer ∧ a.electOrPreviouslyRequired) := by
  have count (q : Holding) : affiliatedShares q ↔ Enough q.votes ∧ Enough q.value := by
    simp [Enough,affiliatedShares,Elections.eighty,Fraction.valid,and_assoc]
  obtain ⟨b,c,d⟩ := v
  simp [linkCheck]
  rw [Bool.eq_iff_iff (b:=b),Bool.eq_iff_iff (b:=c),Bool.eq_iff_iff (b:=d)]
  cases h : a.returningSameParentMonthAfterExitYear <;>
    simp [filesGroup,mayJoin,affiliated,count,h,and_assoc] <;> grind

def twoClasses (convertible : Bool) : List ClassLot :=
  [⟨⟨80,100⟩,⟨80,100⟩,false,false,false,true⟩,
   ⟨⟨0,0⟩,⟨0,1⟩,true,true,true,convertible⟩]
end TaxLaw.CompanyGroupLaw
