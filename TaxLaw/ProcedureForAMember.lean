import TaxLaw.InterestsChangingDuringYear
namespace TaxLaw.MembersLaw
open Lean
def interestReferences (partnerCode : Bool) (changed : Bool) :=
  if changed then (if partnerCode then ["704(b)","706(c)(2)"] else ["706(c)(2)"]) else []
theorem changes_referred (partnerCode changed : Bool) (v : List String) :
    some (interestReferences partnerCode changed) = some v ↔
    (¬changed → v=[]) ∧ (changed → v = (if partnerCode then ["704(b)"] else []) ++ ["706(c)(2)"]) := by
  cases partnerCode <;> cases changed <;> simp [interestReferences,eq_comm]
def auditReference (q : Bool) := if q then ["Ch.63 Subch.C (6221 et seq.)"] else []
theorem items_procedure (q : Bool) (v : List String) :
    some (auditReference q) = some v ↔
    (q → v=["Ch.63 Subch.C (6221 et seq.)"]) ∧ (¬q → v=[]) := by
  cases q <;> simp [auditReference,eq_comm]
def stateProcedure (q : Nat × Bool) :=
  if q.1=2018 then some (true,q.2,true) else none
theorem state_method (q : Nat × Bool) (v : Bool × Bool × Bool) :
    stateProcedure q = some v ↔ q.1=2018 ∧ v.1 ∧ v.2.1=q.2 ∧ v.2.2 := by
  rcases v with ⟨_,_,_⟩;simp [stateProcedure];grind
end TaxLaw.MembersLaw
