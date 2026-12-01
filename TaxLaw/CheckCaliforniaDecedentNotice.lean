import TaxLaw.CheckCaliforniaCalendarPowers

namespace TaxLaw.CheckCalifornia
open Lean California StatutoryCheck

inductive ApplicantCapacity where
  | fiduciaryOfEstate | fiduciaryOfTrust | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure DecedentAccount where
  account : Account
  /-- Second counts relative to birth. Death ends the lifetime. -/
  lifespanSeconds : Nat
  secondDeficiencyArose : Int
  deficiencyCents : Nat
  secondRequested : Int
  requestDate : Date
  capacity : ApplicantCapacity
  applicantLiableForCents : Nat
  requestsDeficiencyNotice : Bool
  writtenInAgencyForm : Bool
  deriving Repr, ToJson, FromJson

structure ServiceDeadline where
  mustServeDeficiencyNoticeWithinMonthsFromRequest : Nat
  nominalLastDay : Date
  deriving Repr, DecidableEq, ToJson

def decedentRun (p : Account) (x : DecedentAccount) : Outcome ServiceDeadline :=
  let beforeDeath := 0 ≤ x.secondDeficiencyArose && x.secondDeficiencyArose < x.lifespanSeconds
  let properRequest := x.secondRequested ≥ x.lifespanSeconds && x.requestsDeficiencyNotice &&
    x.writtenInAgencyForm && (x.capacity != .other || x.applicantLiableForCents != 0)
  recordWhen (x.account == p && x.deficiencyCents > 0 && beforeDeath && properRequest &&
    x.requestDate.year == 2025) x.requestDate.valid "Written request date"
    ⟨4,Procedure.months x.requestDate 4⟩

def decedentLaw (p : Account) (x : DecedentAccount) : Outcome ServiceDeadline → Prop :=
  let duringLife := x.secondDeficiencyArose ≥ 0 ∧ (x.lifespanSeconds : Int) > x.secondDeficiencyArose
  let applicant := x.applicantLiableForCents > 0 ∨
    x.capacity = .fiduciaryOfEstate ∨ x.capacity = .fiduciaryOfTrust
  recordLaw (x.account = p ∧ duringLife ∧ x.deficiencyCents ≠ 0 ∧ applicant ∧
    x.requestsDeficiencyNotice ∧ x.writtenInAgencyForm ∧
    x.requestDate.year = 2025 ∧ (x.lifespanSeconds : Int) ≤ x.secondRequested)
    x.requestDate.valid "Written request date" fun r =>
    r.mustServeDeficiencyNoticeWithinMonthsFromRequest = 4 ∧
    r.nominalLastDay = Procedure.months x.requestDate r.mustServeDeficiencyNoticeWithinMonthsFromRequest

theorem decedent_agrees (p : Account) (x : DecedentAccount) (y : Outcome ServiceDeadline) :
    decedentRun p x = y ↔ decedentLaw p x y := by
  apply record_agrees
  · cases x.capacity <;> simp <;> grind
  · rfl
  · rintro ⟨a,b⟩; simp; grind

def decedentRequest (p : Account) : DecedentAccount :=
  ⟨p,2400000000,2380000000,160000,2400800000,⟨2025,10,31⟩,.other,1,true,true⟩

def fiduciaryNotice (p : Account) : Rule :=
  rule (decedentLaw p) (decedentRun p) (decedent_agrees p) (decedentRequest p)

theorem liability_for_part_and_four_months :
    decedentRun .sales (decedentRequest .sales) = .ordinary ⟨4,⟨2026,2,28⟩⟩ ∧
    decedentRun .sales {decedentRequest .sales with applicantLiableForCents := 0} = .outside ∧
    decedentRun .sales {decedentRequest .sales with secondDeficiencyArose := 2400000000} = .outside := by
  decide +kernel

end TaxLaw.CheckCalifornia
