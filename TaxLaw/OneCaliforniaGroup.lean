import TaxLaw.UnitaryVotingControl
import TaxLaw.LendersAndOrdinaryItems
namespace TaxLaw.CompanyGroupLaw
open Lean
open Multistate (Common oneGroup membershipSurvives)

structure ControlYear where
  present : Common
  previouslyMember : Bool
  restoredImmediatelyOnDisposition : Bool
  restoredBySecondAnniversary : Bool
  boardContinues : Bool
  bindingPreviousChoice : Option Bool
  boardApprovedRevocation : Bool
  deriving Repr,ToJson,FromJson

structure Membership where
  commonControl : Bool
  electionNeeded : Bool
  includedOnThisReport : Bool
  deriving Repr,DecidableEq,ToJson

def choiceInForce (x : ControlYear) :=
   if x.boardApprovedRevocation then x.present.electedThisGroup else
     x.bindingPreviousChoice.getD x.present.electedThisGroup

def stateGroup (x : ControlYear) : Option Membership :=
  let p := x.present
  if p.firstYear<1995 then none else
  let remains := x.previouslyMember && p.corporations≥2 &&
     membershipSurvives x.restoredImmediatelyOnDisposition x.restoredBySecondAnniversary x.boardContinues
  let controlled := oneGroup p || remains
  some ⟨controlled,controlled && p.multipleAvailable,
     controlled && p.unitaryRequirementsMet && (!p.multipleAvailable || choiceInForce x)⟩

def stateControl (x : ControlYear) :=
   let p := x.present
   2≤p.corporations ∧ (p.directMajorityAndConnectedChainMajorities ∨ p.samePersonMajorityEach ∨
      p.majorityStapledEach ∨
      (p.familyMajorityEachWithoutFamilyAttribution ∧ ¬p.provedDifferentControlAndRequestedExclusion) ∨
      (x.previouslyMember ∧ (x.restoredImmediatelyOnDisposition ∨
        (x.restoredBySecondAnniversary ∧ x.boardContinues))))

theorem four_routes_and_continuation (x : ControlYear) (v : Membership) :
   stateGroup x=some v ↔ 1995≤x.present.firstYear ∧ (v.commonControl ↔ stateControl x) ∧
    (v.electionNeeded ↔ v.commonControl ∧ x.present.multipleAvailable) ∧
    (v.includedOnThisReport ↔ v.commonControl ∧ x.present.unitaryRequirementsMet ∧
       (v.electionNeeded → choiceInForce x)) := by
   cases v with
   | mk a b c =>
     simp [stateGroup]
     rw [Bool.eq_iff_iff (b:=a),Bool.eq_iff_iff (b:=b),Bool.eq_iff_iff (b:=c)]
     simp [stateControl,oneGroup,membershipSurvives];grind

theorem prior_election_binds (x : ControlYear) (v : Membership)
    (before : x.bindingPreviousChoice=some false) (denied : x.boardApprovedRevocation=false)
    (still : v.electionNeeded) (done : stateGroup x=some v) : v.includedOnThisReport=false := by
  have h := (four_routes_and_continuation x v).mp done
  simp [choiceInForce,before,denied] at h;grind

structure Facility where
  bank : Conform.Institution
  internationalFacilityHere : Bool
  fedRecognizedSegregatedAccounts : Bool
  intangibles : Nat
  sales : Nat
  deriving Repr,ToJson,FromJson

def bankLocation (x : Facility) :=
  let outside := Conform.coveredInstitution x.bank && x.internationalFacilityHere
  (outside,if outside && x.fedRecognizedSegregatedAccounts then some (x.intangibles,x.sales) else none)

theorem banking_factor_books (x : Facility) (v : Bool × Option (Nat × Nat)) :
    some (bankLocation x)=some v ↔ (v.1 ↔ Conform.coveredInstitution x.bank ∧ x.internationalFacilityHere) ∧
    v.2=(if v.1 ∧ x.fedRecognizedSegregatedAccounts then some (x.intangibles,x.sales) else none) := by
  obtain ⟨b,n⟩ := v
  simp only [bankLocation,Option.some.injEq,Prod.mk.injEq]
  rw [Bool.eq_iff_iff (b:=b)];simp;grind

def continuing (approved : Bool) : ControlYear :=
  ⟨⟨2025,2,false,false,false,false,false,true,true,true⟩,true,false,true,true,some false,approved⟩
end TaxLaw.CompanyGroupLaw
