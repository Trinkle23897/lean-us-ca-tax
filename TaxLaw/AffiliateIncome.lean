import TaxLaw.ExamplesOfCompanies
namespace TaxLaw.EnterpriseLaw
open Lean
open California (Date)
-- Membership and the allocation of income across the part-year
-- boundary must be established under 1504 and the regulations.
-- 1501 does not generally authorize a daily proration of annual income.
structure Member where
    id : Nat
    stillMemberAtYearEnd : Bool
    expressConsentBeforeLastDay : Bool
    joinedMakingConsolidatedReturnAsRequired : Bool
    memberPortionIncome : Int
    outsideMembershipIncome : Int
    deriving Repr,ToJson,FromJson
structure Affiliation where
   qualifiedControlledChainUnder1504 : Bool
   chapterPermitsThisYear : Bool
   allMembersIncludingPartialAndFormerWithCorrectIncomePeriods : Bool
   members : List Member
   deriving Repr,ToJson,FromJson
def consents (x : Member) := x.expressConsentBeforeLastDay || x.joinedMakingConsolidatedReturnAsRequired
def totalInGroup (xs : List Member) := (xs.map Member.memberPortionIncome).sum
def joinedOK (x : Affiliation) :=
   x.allMembersIncludingPartialAndFormerWithCorrectIncomePeriods &&
      !x.members.isEmpty && decide (x.members.map Member.id).Nodup
def joinInstead (x : Affiliation) : Option (Option Int) :=
   if joinedOK x then some
    (if x.qualifiedControlledChainUnder1504 && x.chapterPermitsThisYear && x.members.all consents
      then some (totalInGroup x.members) else none)
   else none
def ConsentingGroup (x : Affiliation) :=
    x.qualifiedControlledChainUnder1504 ∧ x.chapterPermitsThisYear ∧
     ∀ c ∈ x.members, c.joinedMakingConsolidatedReturnAsRequired ∨ c.expressConsentBeforeLastDay
def MayReplaceSeparate (x : Affiliation) (z : Option Int) :=
   joinedOK x ∧ ((ConsentingGroup x ∧ z = some (totalInGroup x.members)) ∨
                    (¬ConsentingGroup x ∧ z = none))
theorem all_must_consent (x : Affiliation) (v : Option Int) :
    joinInstead x = some v ↔ MayReplaceSeparate x v := by
  have h : (x.qualifiedControlledChainUnder1504 && x.chapterPermitsThisYear && x.members.all consents)
      ↔ ConsentingGroup x := by simp [consents,ConsentingGroup,and_assoc,or_comm]
  simp only [joinInstead,MayReplaceSeparate,h];grind
theorem former_member_included (xs : List Member) (m : Member) (other : Int) :
   totalInGroup ({m with stillMemberAtYearEnd := false, outsideMembershipIncome := other}::xs)
    = m.memberPortionIncome+totalInGroup xs := by simp [totalInGroup]
structure RegulatoryQuestion where
   groupMakesConsolidatedReturn : Bool
   duringOrAfterAffiliation : Bool
   secretaryDeemsNecessaryForClearReflectionOrPreventingAvoidance : Bool
   deriving Repr,ToJson,FromJson
inductive RegulatoryEffect where
   | outside | mustPrescribeForGroupAndMembersMayDifferFromSeparateChapter1
   deriving Repr,DecidableEq,ToJson
def prescribe (x : RegulatoryQuestion) : RegulatoryEffect :=
    if x.groupMakesConsolidatedReturn && x.duringOrAfterAffiliation &&
      x.secretaryDeemsNecessaryForClearReflectionOrPreventingAvoidance
    then .mustPrescribeForGroupAndMembersMayDifferFromSeparateChapter1 else .outside
theorem consolidated_power (x : RegulatoryQuestion) (y : RegulatoryEffect) :
    some (prescribe x) = some y ↔
      (y = .mustPrescribeForGroupAndMembersMayDifferFromSeparateChapter1 ↔
        x.groupMakesConsolidatedReturn ∧ x.duringOrAfterAffiliation ∧
        x.secretaryDeemsNecessaryForClearReflectionOrPreventingAvoidance) := by
    cases y <;> simp [prescribe,and_assoc]
inductive Topic where
   | deficiencyMailLimits | allocationAmongRelatedTrades
   deriving Repr,ToJson,FromJson,DecidableEq
def related : Topic → String
   | .deficiencyMailLimits => "US:6503/a/1"
   | .allocationAmongRelatedTrades => "US:482"
theorem other_group_rules (q : Topic) (s : String) :
    some (related q) = some s ↔ (q = .deficiencyMailLimits ∧ s = "US:6503/a/1") ∨
       (q = .allocationAmongRelatedTrades ∧ s = "US:482") := by
    cases q <;> simp [related,eq_comm]
end TaxLaw.EnterpriseLaw
