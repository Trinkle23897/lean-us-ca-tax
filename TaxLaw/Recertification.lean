import TaxLaw.FamilyRoles
namespace TaxLaw.FilingCredit
open Lean
open PersonalCredit

inductive FamilyOfCredit where
  | earned | childIncludingODC | educationAOTC
  deriving Repr, FromJson, ToJson, DecidableEq

inductive Reason where
  | mathOrClerical | previouslyIneligibleChildOnly | other
  deriving DecidableEq, Repr, FromJson, ToJson

-- The barred years are those in the controlling final determinations.
-- Recertification depends on the most recent non-math denial for THIS
-- credit. Math errors after an earlier denial do not erase that denial.
structure Disallowance where
  credit : FamilyOfCredit
  yearOfClaim : Nat
  latestSustainedReductionKnownAtFiling : Option (Nat × Reason)
  restoredAndNoLaterSubstantiveDenial : Bool
  claimingEICWithoutQC : Bool
  fraudWindowBase : Option Nat
  recklessWindowBase : Option Nat
  filed8862AndFurnishedRequiredProof : Bool
  deriving Repr, ToJson, FromJson

def affected (c : FamilyOfCredit) := if c == .earned then 1996 else 2015

def newProof (d : Disallowance) :=
  !d.restoredAndNoLaterSubstantiveDenial &&
  d.latestSustainedReductionKnownAtFiling.any (fun (y,r) =>
    affected d.credit < y && y < d.yearOfClaim && r != .mathOrClerical &&
    !(r == .previouslyIneligibleChildOnly && d.credit == .earned && d.claimingEICWithoutQC))

def history (d : Disallowance) : Denied :=
  ⟨d.fraudWindowBase,d.recklessWindowBase,newProof d,d.filed8862AndFurnishedRequiredProof⟩

def inWindow (d : Disallowance) :=
  d.fraudWindowBase.any (stillBarred 10 d.yearOfClaim) ||
  d.recklessWindowBase.any (stillBarred 2 d.yearOfClaim)

structure Action where
  blockedThisYear : Bool
  attach8862IfSeekingCredit : Bool
  mayProceedSubjectToOrdinaryEligibility : Bool
  deriving Repr, ToJson, DecidableEq

def recertify (d : Disallowance) : Action :=
  ⟨inWindow d,!inWindow d && newProof d,!disallowed d.yearOfClaim (history d)⟩

theorem administrative_effect (d : Disallowance) :
    let a := recertify d
    a.mayProceedSubjectToOrdinaryEligibility = true ↔
      ¬a.blockedThisYear ∧ (a.attach8862IfSeekingCredit → d.filed8862AndFurnishedRequiredProof) := by
  simp [recertify,history,inWindow,disallowed]; grind

theorem effective_period (years base claim : Nat) :
    stillBarred years claim base = true ↔ base+1 ≤ claim ∧ claim ≤ base+years := by
  simp [stillBarred]; omega

theorem last_year_included (base : Nat) :
    stillBarred 2 (base+2) base ∧ !stillBarred 2 (base+3) base ∧
    stillBarred 10 (base+10) base ∧ !stillBarred 10 (base+11) base := by
  simp [stillBarred]

theorem no_form_only_child (d : Disallowance) (year : Nat) (c : d.credit = .earned)
    (earlier : d.latestSustainedReductionKnownAtFiling = some (year,.previouslyIneligibleChildOnly))
    (now : d.claimingEICWithoutQC) :
    (recertify d).attach8862IfSeekingCredit = false ∧
      (recertify d).mayProceedSubjectToOrdinaryEligibility = !inWindow d := by
  simp [recertify,history,newProof,earlier,c,now,disallowed,inWindow]

theorem math_error (d : Disallowance) (y : Nat)
    (h : d.latestSustainedReductionKnownAtFiling = some (y,.mathOrClerical)) :
    newProof d = false := by simp [newProof,h]

-- Publication 596, examples 3 and 4. Local timing model for ONE
-- 2024 EIC denial. If 2025 had already been filed, the first
-- barred year is 2026. This is not a CA or a general finality rule.
def example596 (filedBeforeDenial : Bool) (checkYear : Nat) : Disallowance :=
  let base := if filedBeforeDenial then 2025 else 2024
  ⟨.earned,checkYear,if checkYear ≤ base then none else some (2024,.other),
    false,false,none,some base,false⟩

theorem finality_moves_window :
    recertify (example596 false 2025) = ⟨true,false,false⟩ ∧
    recertify (example596 true 2025) = ⟨false,false,true⟩ ∧
    recertify (example596 false 2027) = ⟨false,true,false⟩ ∧
    recertify (example596 true 2027) = ⟨true,false,false⟩ ∧
    recertify (example596 true 2028) = ⟨false,true,false⟩ := by decide

def reports : Disallowance := ⟨.earned,2025,some (2023,.previouslyIneligibleChildOnly),false,
    true,none,none,false⟩
end TaxLaw.FilingCredit
