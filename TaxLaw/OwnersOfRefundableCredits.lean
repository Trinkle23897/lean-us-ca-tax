import TaxLaw.GroupCreditAvailability
namespace TaxLaw.ConstructionLaw
open Lean
open Conform (Capped Member)
inductive Recipient where
 | individualOrFiduciary | cCorporation | sCorporation | partnershipOrLlcAsPartnership
 deriving DecidableEq,Repr,ToJson,FromJson
/-- Amounts belong to this owner after valid allocation or assignment
    of the underlying credit. IDs are local labels, never tax IDs. -/
structure Share where
 owner : Nat
 recipient : Recipient
 direct : Nat
 passedFromPartnershipSOrLlc : Nat
 originallyAssigned : Nat
 portionToConvert : Nat
 ownerFormAttachedIfGroup : Bool
 deriving Repr,ToJson,FromJson
def authorizedFor (company : Bool) : Recipient :=
 if company then .cCorporation else .individualOrFiduciary
def validShare (company group : Bool) (x : Share) (m : Member) :=
 x.recipient == authorizedFor company &&
 x.direct+x.passedFromPartnershipSOrLlc+x.originallyAssigned == m.businessAvailable &&
 x.portionToConvert ≤ m.otherwiseUsableSubjectToCap &&
 (!group || x.portionToConvert == 0 || x.ownerFormAttachedIfGroup)

structure Election3870 where
 tested : Aggregate
 allOwnersInUnitOrder : List Share
 filedOriginalOnTime : Bool
 prescribedFormAndGroupAllocationVerified : Bool
 deriving Repr,ToJson,FromJson
def sameElection (company : Bool) (x : Election3870) (a : Capped) :=
 let xs := x.allOwnersInUnitOrder
 let g := x.tested.unit
 x.filedOriginalOnTime && x.prescribedFormAndGroupAllocationVerified &&
 decide (xs.map Share.owner).Nodup && xs.length == g.members.length &&
 (xs.zip g.members).all (fun p => validShare company g.requiredOrAuthorizedCombined p.1 p.2) &&
 a.solelyBecauseOfCap > 0 && (xs.map Share.portionToConvert).sum == a.solelyBecauseOfCap
def originVersion (later : Bool) := if later then CapVersion.chapter344 else .chapter42
def election (later company : Bool) (x : Election3870) : Option Nat := do
 let a ← checkGroup (originVersion later) x.tested
 if sameElection company x a then some a.solelyBecauseOfCap else none

def Converted (later company : Bool) (x : Election3870) (v : Nat) :=
 let g := x.tested.unit
 let xs := x.allOwnersInUnitOrder
 inForce (originVersion later) (testOf x.tested)=some true ∧ Conform.belongs g ∧
 x.filedOriginalOnTime ∧ x.prescribedFormAndGroupAllocationVerified ∧
 (xs.map Share.owner).Nodup ∧ xs.length = g.members.length ∧
 (∀ p ∈ xs.zip g.members, validShare company g.requiredOrAuthorizedCombined p.1 p.2) ∧
 0 < v ∧ (xs.map Share.portionToConvert).sum = v ∧
 v = Conform.otherwiseUsable g - (Conform.capped g).current
theorem all_or_none (later company : Bool) (x : Election3870) (v : Nat) :
 election later company x=some v ↔ Converted later company x v := by
  simp [election,checkGroup,sameElection,Converted,Conform.capped,and_assoc]
  grind
theorem pass_through_owner (company group : Bool) (x : Share) (m : Member)
    (h : validShare company group x m) :
    x.recipient ≠ .sCorporation ∧ x.recipient ≠ .partnershipOrLlcAsPartnership ∧
      x.portionToConvert ≤ m.otherwiseUsableSubjectToCap ∧
      (group → x.portionToConvert > 0 → x.ownerFormAttachedIfGroup) := by
  cases company <;> simp [validShare,authorizedFor] at h <;> grind
theorem assignment_unique (later company : Bool) (x : Election3870) (v : Nat)
    (h : election later company x=some v) (i j : Share)
    (hi : i ∈ x.allOwnersInUnitOrder) (hj : j ∈ x.allOwnersInUnitOrder) (eqn : i.owner = j.owner) :
    i=j := by
  have nd := ((all_or_none ..).mp h).2.2.2.2.1
  generalize x.allOwnersInUnitOrder = xs at *
  induction xs with
  | nil => contradiction
  | cons a rest ih => simp at nd hi hj; grind
end TaxLaw.ConstructionLaw
