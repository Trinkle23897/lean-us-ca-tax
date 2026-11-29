import TaxLaw.ContinuousClaim
namespace TaxLaw.JointCondition
open Lean
open Relief Realty
structure VeteranBill where
  continueUnder279 : Bool
  escapeOnTransfer276_3 : Bool
  noDwellingBar : Bool
  estimatedExemptCents : Option Nat
  estimatedBasicLevyCents : Option Nat
  deriving Repr, DecidableEq, ToJson

def lostDwelling (x : ExistingClaim) :=
  match x.record.occupation with
  | .destroyed .. => !remains x
  | _ => false

-- For a claimant receiving this exemption whose habitation is
-- interrupted by damage, use §279(b)(2)(B) in §205.5.
def continuingRecord (x : ExistingClaim) :=
  match x.record.occupation with
  | .damaged .. => {x.record with occupation := if remains x then .principal else x.record.occupation}
  | _ => x.record

def exemptionQuote (x : ExistingClaim) : Option Nat :=
  if continuing x then
    let q := (assessedShare (continuingRecord x)).toOption
    q.bind (fun r => if r.allowed then some r.exemptCents else none)
  else if lostDwelling x then some 0 else none

def veteranBill (x : ExistingClaim) : Except String VeteranBill :=
  if !x.grantedWhileQualified || !x.record.applicableTextConfirmed ||
      (x.transferredToIneligible && !x.titleChanged) then
    .error "Check original grant, 2025 law and transfer facts."
  else
    let e := exemptionQuote x
    .ok ⟨continuing x,x.transferredToIneligible,lostDwelling x,e,
         e.map (fun val => California.ppm (x.record.assessedCents-val) 10000)⟩
theorem assessment_limits (x : ExistingClaim) (r : VeteranBill) (h : veteranBill x = .ok r) :
    (r.escapeOnTransfer276_3 → ¬r.continueUnder279) ∧
    (r.estimatedExemptCents.isSome → r.noDwellingBar ∨ r.continueUnder279) ∧
    (r.noDwellingBar → r.estimatedExemptCents = some 0) := by
  unfold veteranBill at h
  split at h <;> try contradiction
  rw [←Except.ok.inj h]
  have pn : lostDwelling x → ¬remains x := by cases k : x.record.occupation <;> simp [lostDwelling,k]
  dsimp only
  unfold exemptionQuote
  by_cases c : continuing x <;> by_cases d : lostDwelling x <;>
    simp only [c,d,↓reduceIte] <;> simp [continuing] at * <;> grind

def formerClaim (o : Occupation) : ExistingClaim :=
  ⟨{veteran 76000 350000 with assessedCents := 35000000, occupation := o},
    true,true,false,false,false,false,false⟩
def burnedHouse (declared : Bool) :=
  formerClaim (.destroyed true declared true true)
def careResidence (otherTenant : Bool) :=
  formerClaim (.careFacility true true true otherTenant)
def transferHome (toIneligible : Bool) :=
  {formerClaim .principal with titleChanged := true,transferredToIneligible := toIneligible}
end TaxLaw.JointCondition
