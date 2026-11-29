import TaxLaw.ParentsFiling
namespace TaxLaw.ParentLaw
open Lean
open TaxCode.Individual (Filing)
structure Statement where
  filing : Filing
  dependent : Bool
  ids : FilingCredit.Roles
  excludedAssistance : Nat
  taxedAssistance : Nat
  federalCareBeforeLimit : Int
  stateCareBeforeLimit : Int
  stateFamilyGround : California.FamilyCredit
  assessedTax : TaxPair
  deriving DecidableEq,ToJson,Repr
def forSide (x : FamilyYear) (b : Bool) : Statement :=
  let c := x.family
  ⟨fileAs c b,claims c b,assignedRoles c b,(benefits x b).1,(benefits x b).2,
   bothCare false x b,bothCare true x b,choice (homeAt x b),assessed x b⟩
structure Report where
  firstIsCustodian : Bool
  validTransfer : Bool
  first : Statement
  second : Statement
  sumOfSeparateNetTaxes : Int
  deriving DecidableEq,ToJson,Repr
def pairedReport (x : FamilyYear) : Report :=
  let a := forSide x true
  let b := forSide x false
  ⟨livesWithFirst x.family,relinquished x.family,a,b,a.assessedTax.combined+b.assessedTax.combined⟩

-- The final sum is for comparison. Neither parent claims the other's
-- refund and no employer withholding or payments enter either return.
def twoParents (x : FamilyYear) : Except String Report :=
  if !ordinaryYear x then .error "Household, assistance, or documentation outside the paired 2025 return assumptions"
  else match certifyParent x true, certifyParent x false with
  | .error m, _ => .error ("First return: " ++ m)
  | _, .error m => .error ("Second return: " ++ m)
  | .ok _, .ok _ => .ok (pairedReport x)
def Agrees (x : FamilyYear) (b : Bool) : Prop :=
 ∃ r, Personal.calculate (returnInput x b) = .ok r ∧
    r.events.kin = some [expectedRoles x.family b] ∧ readBoth r = assessed x b
theorem matches_one (x : FamilyYear) (b : Bool) :
   (∃ a, certifyParent x b = .ok a) ↔ Agrees x b := by
  simp [paired_statement,Agrees]
theorem reconciled (x : FamilyYear) (r : Report) :
  twoParents x = .ok r ↔ ordinaryYear x ∧ Agrees x true ∧ Agrees x false ∧ r = pairedReport x := by
  rw [←matches_one,←matches_one]
  unfold twoParents
  cases ordinaryYear x <;> cases certifyParent x true <;> cases certifyParent x false <;> simp [eq_comm]

theorem separately_reported (x : FamilyYear) (r : Report) (h : twoParents x = .ok r) :
    let a := r.first
    let b := r.second
    let u := a.assessedTax.us
    let v := b.assessedTax.us
    ¬ Kin.collision (expectedRoles x.family true) (expectedRoles x.family false) ∧
    a.dependent ≠ b.dependent ∧ ¬ (a.filing = .hoh ∧ b.filing = .hoh) ∧
    ¬ (a.stateFamilyGround = .jointCustody ∧ b.stateFamilyGround = .jointCustody) ∧
    u.childOrOther + u.additionalChild + v.childOrOther + v.additionalChild ≤ 2200 ∧
    u.additionalChild + v.additionalChild ≤ 1700 ∧
    r.sumOfSeparateNetTaxes = u.net+a.assessedTax.ca.net+v.net+b.assessedTax.ca.net := by
  rw [((reconciled x r).mp h).2.2.2]
  have p := no_conflicting_roles x.family
  have q := not_both_households x.family
  have a := maximum_one_claim x
  dsimp only [pairedReport,forSide,assessed]
  refine ⟨p.1,p.2.1,?_,?_,a.1,a.2,by omega⟩
  · simp [fileAs];grind
  · exact q.2
end TaxLaw.ParentLaw
