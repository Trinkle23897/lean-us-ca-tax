import TaxLaw.RentalElements
namespace TaxLaw.Norms
open Lean
open California (Date)
-- Use verified due dates after any valid extensions. Section (d)
-- speaks of the first lease. Reg. 1661(b)(2) takes the later
-- of the first-lease and first-California-entry reporting periods.
structure FilingTime where
  firstLeaseDeadline : Date
  entryDeadline : Date
  timelyFormOrOtherApprovedMethod : Bool
  filed : Option Date
  deriving ToJson,FromJson,Repr

def timing (reg : Bool) (x : FilingTime) :=
  x.timelyFormOrOtherApprovedMethod && x.filed.any (fun f =>
    f.stamp ≤ (if reg then max x.firstLeaseDeadline.stamp x.entryDeadline.stamp
               else x.firstLeaseDeadline.stamp))
def resolvedChoice (x : FilingTime) :=
  if timing true x = timing false x then some (timing false x) else none
theorem later_entry (x : FilingTime) :
    resolvedChoice x = none ↔
      x.timelyFormOrOtherApprovedMethod ∧ ∃ d, x.filed = some d ∧
          x.firstLeaseDeadline.stamp < d.stamp ∧ d.stamp ≤ x.entryDeadline.stamp := by
  cases h : x.filed <;> simp [resolvedChoice,timing,h];grind

-- The return procedure applies to an election the purchaser
-- wishes to make. The non-revocation and ongoing obligations
-- require an election already made for this equipment.
theorem mobile_procedure :
    Quoted.interpret (.directive electMT6094) (some true) (conveyed none none (some true)) =
       yesEntry .require true ∧
    Quoted.interpret (.directive electMT6094) (some true) (conveyed none none (some false)) = .review := by
  have k : electMT6094.valid := by check_words
  refine ⟨consequence electMT6094 _ _ _ _ k rfl (by simp) rfl,?_⟩
  simp only [Quoted.interpret,Quoted.Piece.valid,k,Bool.not_true,Bool.false_eq_true,ite_false]
  rfl
theorem binding_equipment (chosen : Bool) :
    Quoted.interpret (.directive afterPaid6094) (some chosen) (conveyed none none) = withinCase .require chosen ∧
    Quoted.interpret (.directive noRecall6094) (some chosen) (conveyed none none) = withinCase .forbid chosen ∧
    (report .forbid (candidates .forbid .sufficient (some true)) (some true)).assessmentOfObservedEntry =
      some .no :=
  ⟨ordinary_context afterPaid6094 _ _ (by check_words) rfl rfl rfl,
    ordinary_context noRecall6094 _ _ (by check_words) rfl rfl rfl,rfl⟩

inductive Bill where
  | separate (baseIncludingRequiredCharges salesUseReimbursement : Nat)
  | lumpSum (total : Nat)
  | nominalDetermination (fairValue : Nat)
  deriving ToJson,FromJson,Repr
def rentBase (rate : Nat) : Bill → Nat
  | .separate taxable _ | .nominalDetermination taxable => taxable
  | .lumpSum total =>
    let d := 1000000+rate
    (1000000*total+d/2)/d
theorem same_fair_value (a u rate : Nat) :
    Quoted.interpret (.directive noReimbursed6094) (some true) (conveyed none none) = yesEntry .deny true ∧
    rentBase rate (.separate a u) = rentBase rate (.separate a 0) ∧
    (SalesAct.measure u (.onlyMTELease true a none)).1 = a ∧
    rentBase 60000 (.lumpSum 10600) = 10000 ∧ rentBase 65000 (.lumpSum 10600) = 9953 :=
  ⟨legal_finding noReimbursed6094 (by check_words) rfl rfl _ rfl,rfl,rfl,rfl,rfl⟩
end TaxLaw.Norms
