import TaxLaw.StatutoryCheck

namespace TaxLaw.CheckAdvocate
open Lean StatutoryCheck

inductive Reporter where
  | nationalAdvocate | delegate | indirect | other
  deriving DecidableEq, Repr, FromJson, ToJson

inductive Employee where
  | localAdvocateOffice | elsewhereInAdvocateOffice | outsideOffice
  deriving DecidableEq, Repr, FromJson, ToJson

structure Office where
  assignedToState : Nat
  counselInOffice : Bool
  counselReportsDirectlyTo : Reporter
  employee : Employee
  appropriateIRSSupervisor : Bool
  deriving Repr, FromJson, ToJson

structure Duties where
  mustAppointLocalAdvocates : Bool
  additionalAdvocatesNeededInThisState : Nat
  responsibleAndEmpoweredToAppointCounsel : Bool
  counselAppointmentWithinMandate : Bool
  authorityToEvaluateOrTakePersonnelActionIncludingDismissal : Bool
  mayConsultInCarryingOutTheseDuties : Bool
  deriving DecidableEq, Repr, ToJson

def amended (x : Office) : Duties :=
  ⟨true, 1 - x.assignedToState, true,
   x.counselInOffice && [.nationalAdvocate, .delegate].contains x.counselReportsDirectlyTo,
   x.employee != .outsideOffice, x.appropriateIRSSupervisor⟩

/-- Public Law 119-139 §2 writes a new (II) and extends old (II), now (III),
    back to §1102 of the 1998 Act. §7803(c)(2)(D)(ii) gives permission to consult. -/
def Authority (x : Office) (r : Duties) : Prop :=
  r.mustAppointLocalAdvocates ∧
  1 ≤ r.additionalAdvocatesNeededInThisState + x.assignedToState ∧
  (r.additionalAdvocatesNeededInThisState = 0 ∨
   r.additionalAdvocatesNeededInThisState + x.assignedToState = 1) ∧
  r.responsibleAndEmpoweredToAppointCounsel ∧
  (r.counselAppointmentWithinMandate ↔ x.counselInOffice ∧
    (x.counselReportsDirectlyTo = .nationalAdvocate ∨ x.counselReportsDirectlyTo = .delegate)) ∧
  (r.authorityToEvaluateOrTakePersonnelActionIncludingDismissal ↔
    x.employee = .localAdvocateOffice ∨ x.employee = .elsewhereInAdvocateOffice) ∧
  (r.mayConsultInCarryingOutTheseDuties ↔ x.appropriateIRSSupervisor)

theorem responsibilities (x : Office) (r : Duties) : amended x = r ↔ Authority x r := by
  have employees (e : Employee) :
      e ≠ .outsideOffice ↔ e = .localAdvocateOffice ∨ e = .elsewhereInAdvocateOffice := by
    cases e <;> simp
  cases r
  simp only [Authority, amended, Duties.mk.injEq]
  rw [Bool.eq_iff_iff (a := x.counselInOffice && _), Bool.eq_iff_iff (a := x.employee != _),
    Bool.eq_iff_iff (a := x.appropriateIRSSupervisor)]
  simp [← employees]
  grind

def Law (x : Office) (y : Outcome Duties) :=
  ∃ d, Authority x d ∧ y = .ordinary d

theorem agrees (x : Office) (y : Outcome Duties) :
    .ordinary (amended x) = y ↔ Law x y := by simp [Law, ← responsibilities, eq_comm]

def office : Rule :=
  rule Law (fun x => .ordinary (amended x)) agrees ⟨0,true,.delegate,.elsewhereInAdvocateOffice,true⟩

theorem personnel_authority_added (x : Office) :
    (x.employee ≠ .localAdvocateOffice ∧
      (amended x).authorityToEvaluateOrTakePersonnelActionIncludingDismissal) ↔
      x.employee = .elsewhereInAdvocateOffice := by
  cases h : x.employee <;> simp [amended, h]

end TaxLaw.CheckAdvocate
