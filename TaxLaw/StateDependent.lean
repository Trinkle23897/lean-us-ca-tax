import TaxLaw.ExemptionSchedule
namespace TaxLaw.JointCondition
open Lean
open TaxCode.Individual California PersonalCredit Personal
-- This additional claim has no other federal or California consequence.
-- The preceding computation must include all other elections and people.
structure Omitted where
  proof3568 : NoID
  qualifiedUnder17056and151 : Bool
  distinctFromAllOtherClaimsAndUSSchedule : Bool
  onlyChangesStateExemption : Bool
  deriving Repr, ToJson, FromJson

def permitted (x : Omitted) :=
  x.qualifiedUnder17056and151 && accepted (.alternate x.proof3568)

def stateOnly (p : Prepared) (extra : List Omitted) :=
  let more := (extra.filter permitted).map (fun q =>
    ({age := q.proof3568.ageAtTest,student := q.proof3568.student,ssn := false,monthsWithTaxpayer := 0} : Dependent))
  {p with h := {p.h with dependents := p.h.dependents ++ more}}

structure Only3568 where
  filing : Input
  extra : List Omitted
  deriving Repr, ToJson, FromJson
structure Claimed3568 where
  acceptedOnThisPath : List Bool
  beforeProration : Int
  beforeChangeUsed : Int
  result : Output
  deriving ToJson, Repr

def additionalState (x : Only3568) (p : Prepared) (us : Output) : Claimed3568 :=
  let t := stateOnly p x.extra
  ⟨x.extra.map permitted,exemption t.stateHousehold t.state.spouseDependent us.federal.line.agi,
    us.california.exemptionCredit,finish x.filing t us.federal⟩

def e3568 (x : Only3568) : Except String Claimed3568 := do
  if !x.extra.all (fun q => q.distinctFromAllOtherClaimsAndUSSchedule && q.onlyChangesStateExemption) then
    throw "Review duplicate claims and other tax consequences before adding a dependent under Form 3568"
  let p ← prepare x.filing
  let u ← checkOutput x.filing p (Personal.compute x.filing p)
  let tax := additionalState x p u
  let t := stateOnly p x.extra
  California.checkState t.stateHousehold t.state x.filing.base.californiaItemize tax.result.california
  return tax

theorem no_federal_effect (x : Only3568) (r : Claimed3568) (h : e3568 x = .ok r) :
    ∃ before, Personal.calculate x.filing = .ok before ∧
    r.result.federal = before.federal ∧
    r.result.netTax = before.federal.line.netTax+r.result.california.netTax := by
  unfold e3568 at h
  split at h <;> try contradiction
  cases k : prepare x.filing <;> simp only [k,Bind.bind,Except.bind] at h <;> try contradiction
  rename_i p
  cases e : checkOutput x.filing p (Personal.compute x.filing p) <;> simp only [e] at h <;> try contradiction
  rename_i u
  split at h <;> try contradiction
  rw [←Except.ok.inj h]
  refine ⟨u,?_,rfl,rfl⟩
  unfold Personal.calculate Personal.calculateWith
  simp only [k,Bind.bind,Except.bind]
  exact e

theorem identification_value (x : Only3568) (p : Prepared) (base : Output) :
    (additionalState x p base).beforeProration =
      exemption p.stateHousehold p.state.spouseDependent base.federal.line.agi +
      pos (475-creditLoss p.h.filing base.federal.line.agi) * (x.extra.filter permitted).length := by
  simp only [additionalState,stateOnly,exemption,Prepared.stateHousehold,creditLoss,
    List.length_append,List.length_map,Int.natCast_add,Int.mul_add,Int.add_assoc]
  rfl

def supporting (name : Paper) (photo : Bool) : EvidenceItem :=
  ⟨name,true,true,photo,true,true⟩
def studentAbroad (pass : Bool) (age : Nat) : Only3568 :=
  let docs := if pass then [supporting .passport true]
    else [supporting .school false,supporting .birth false]
  let q : Omitted := ⟨⟨true,true,true,true,age,true,docs⟩,true,true,true⟩
  ⟨{Cases.baseline with base := {Cases.baseline.base with household := California.Examples.worker}},[q]⟩
theorem photograph_limit :
    (studentAbroad false 17).extra.map permitted = [true] ∧
    (studentAbroad false 18).extra.map permitted = [false] ∧
    (studentAbroad true 18).extra.map permitted = [true] := by decide +kernel
end TaxLaw.JointCondition
