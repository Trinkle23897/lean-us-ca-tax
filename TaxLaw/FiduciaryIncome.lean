import TaxLaw.ForeignInclusions

namespace TaxLaw.Listed
open SourceReading Lean

structure ING where
  year : Nat
  grantor : Bool
  nongrantorFederal : Bool
  incomplete2511 : Bool
  charitableRemainder664 : Bool
  nongrantorState : Bool
  timelyIrrevocableResidentElection541 : Bool
  distributableNetIncome : Nat
  eligibleTo501c3 : Nat
  incomeIfEntirelyGrantor : Nat
  deriving Repr, FromJson, ToJson

def ingCovered (x : ING) :=
  x.year ≥ 2023 && x.grantor && x.nongrantorFederal && x.incomplete2511 && !x.charitableRemainder664

def ingRelief (x : ING) := x.nongrantorState && x.timelyIrrevocableResidentElection541 &&
  10*x.eligibleTo501c3 ≥ 9*x.distributableNetIncome

structure Treatment where
  includedByGrantor : Nat
  residentNongrantorTreatment : Bool
  distributionsUnder17745 : Bool
  deriving Repr, ToJson, DecidableEq

def normal (x : ING) : Treatment := ⟨x.incomeIfEntirelyGrantor,false,true⟩
def charity (_ : ING) : Treatment := ⟨0,true,true⟩
def deemedOwner (x : ING) := if ingRelief x then charity x else normal x

def incompleteGift : Article "CA:17082" :=
  ⟨checked ingCovered ingRelief normal charity deemedOwner (fun _ _ => rfl)⟩

theorem irrevocable_required (x : ING) (h : x.timelyIrrevocableResidentElection541 = false) :
    (deemedOwner x).includedByGrantor = x.incomeIfEntirelyGrantor := by
  simp [deemedOwner,ingRelief,normal,h]

theorem distribution_rule (x : ING) : (deemedOwner x).distributionsUnder17745 = true := by
  simp only [deemedOwner]; split <;> rfl

structure TrustOwner where
  personal : Personal.Input
  portion : ING
  onlyUnreportedPositiveOrdinaryIncomeNo17745Events : Bool
  deriving ToJson, FromJson, Repr
structure Owner where
  finding : Treatment
  owner : Personal.Output
  deriving ToJson, Repr

/-- Grantor's return only. The trust and beneficiaries are separate
    taxpayers. No exclusion of their taxation is implied. -/
def result (r : TrustOwner) : Except String Owner := do
  let i := r.portion
  let x := r.personal
  let c := x.base.california
  if !ingCovered i || i.year != 2025 || !r.onlyUnreportedPositiveOrdinaryIncomeNo17745Events ||
      i.distributableNetIncome == 0 || i.eligibleTo501c3 > i.distributableNetIncome ||
      c.residence.source?.isSome || c.adjustments.otherAdditions != 0 || x.child.isSome ||
      c.claims.earned.isSome || x.base.household.otherIncome != 0 then
    throw "Verify trust identity, attribution and distributions. Compute beneficiary and fiduciary returns separately."
  let a := deemedOwner i
  let s := {c with adjustments := {c.adjustments with otherAdditions := a.includedByGrantor}}
  let y ← Personal.calculate {x with base := {x.base with california := s}}
  return ⟨a,y⟩

def beneficiary (gifted : Nat) : TrustOwner :=
  ⟨Cases.baseline,⟨2025,true,true,true,false,true,true,100000,gifted,100000⟩,true⟩

set_option maxRecDepth 100000
theorem exact_distribution :
    let tax := fun n => (result (beneficiary n)).toOption.map
      (fun y => (y.owner.federal.line.agi,y.owner.california.worldAGI))
    tax 89999 = some (100000,200000) ∧ tax 90000 = some (100000,100000) := by decide +kernel

inductive EntityRule
  | m | exempt852b5 | gain852b3D | report852g1A
  | s | after1371f | cares2303a2C | ira10101a4Bii
  deriving DecidableEq

inductive Route
  | federalSubjectToOverrides | state17145 | state17145a | inapplicable
  deriving DecidableEq

def subchapter : EntityRule → Route
  | .s | .m => .federalSubjectToOverrides
  | .exempt852b5 => .state17145
  | .report852g1A => .state17145a
  | _ => .inapplicable

def sRules : Article "CA:17087.5" :=
  ⟨direct (fun r => [.s,.after1371f].contains r) subchapter⟩
def fundRules : Article "CA:17088" :=
  ⟨direct (fun r => [.m,.exempt852b5,.gain852b3D,.report852g1A].contains r) subchapter⟩
def excludedChanges : Article "CA:17088.1" :=
  ⟨direct (fun r => [.cares2303a2C,.ira10101a4Bii].contains r) subchapter⟩

structure Member where
  statePartnership : Bool
  membership : Bool
  economic : Bool
  chapter10 : Int
def shares (m : Member) : Bool := m.statePartnership && (m.membership || m.economic)
def interestInLLC : Article "CA:17087.6" := ⟨direct shares Member.chapter10⟩

theorem economic_interest (m : Member) (e : m.economic = true) :
    shares m = m.statePartnership := by simp [shares,e]

end TaxLaw.Listed
