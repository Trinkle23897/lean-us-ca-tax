import TaxLaw.DebtBallot
import TaxLaw.AnnualHomeTax
namespace TaxLaw.CountyCharge
open Lean
open California

structure Resolution where
  firstAssessmentYear : Nat
  passedBeforeFirstYearDeadline : Bool
  supersededForThisYear : Bool
  deriving ToJson, FromJson, Repr

def binding (o : Option Resolution) (year : Nat) :=
  o.any fun r => r.firstAssessmentYear ≤ year && r.passedBeforeFirstYearDeadline && !r.supersededForThisYear

theorem valid_order (o : Option Resolution) (year : Nat) :
    binding o year = true ↔ ∃ r, o = some r ∧
      r.firstAssessmentYear ≤ year ∧ r.passedBeforeFirstYearDeadline ∧ r.supersededForThisYear = false := by
  cases o <;> simp [binding,and_assoc]

structure Plan where
  assessment : Property.Base
  marketDollars : Nat
  relief : Realty.Exemptions
  outstandingDebts : List Debt
  independentDirectEntriesCents : List Nat
  enteredAsOneCombinedTax : Bool
  evenOrder? : Option Resolution
  oddCentToSecond : Bool
  /-- County treatment of each rate and charge, authorization of
      all rates, true enrollment value and board adjustments. -/
  ordinarySecuredRollAndApplicableLocalOrdersVerified : Bool
  deriving Repr, ToJson, FromJson

def Plan.rates (x : Plan) := x.outstandingDebts.map Debt.necessaryAuthorizedRatePPM
def Plan.lien (x : Plan) : Realty.Lien :=
  ⟨x.assessment,x.marketDollars,x.relief,x.rates.sum,x.independentDirectEntriesCents.sum⟩

def Plan.entries (x : Plan) (p : Property.Bill) :=
  enter p x.rates x.independentDirectEntriesCents x.enteredAsOneCombinedTax (binding x.evenOrder? 2025)

def extend (x : Plan) : Except String Property.Bill := do
  if !x.ordinarySecuredRollAndApplicableLocalOrdersVerified || !x.outstandingDebts.all admitted then
    throw "Check authorities, vote counts, proposition terms and county roll restrictions"
  return x.entries (← Realty.annual x.lien)

theorem allowable (x : Plan) (b : Property.Bill) (h : extend x = .ok b) :
    (∀ rate ∈ x.outstandingDebts, constitutional rate) ∧
    b.totalCents = b.basicCents+b.debtCents+b.directCents ∧
    ∃ original, Realty.annual x.lien = .ok original ∧ b = x.entries original := by
  unfold extend at h
  split at h
  · simp [Bind.bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at h
  · rename_i ok
    have all : x.outstandingDebts.all admitted := by grind
    cases g : Realty.annual x.lien <;> simp [g,Bind.bind,Except.bind] at h
    cases h
    exact ⟨fun r m => (need_authority r (List.all_eq_true.mp all _ m)).1,
      (no_double_cents _ _ _ _ _).1,_,rfl,rfl⟩

-- Aggregate the two columns of the roll under §§2152,
-- 2605–06 and 2700–02. Split personal property only on order.
def extendedRows (both : Bool) (charges : List (Nat × Nat × Bool)) :=
  charges.map fun (re,ps,odd) => Property.installments re ps odd both

theorem column_totals (both : Bool) (xs : List (Nat × Nat × Bool)) :
    let due := extendedRows both xs
    (due.map Prod.fst).sum + (due.map Prod.snd).sum =
      (xs.map (fun p => p.1+p.2.1)).sum := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨r,s,o⟩ := p
    have i := Property.installments_preserve r s o both
    simp only [extendedRows,List.map_cons,List.sum_cons] at *
    omega

theorem odd_installment (re ps : Nat) (odd both : Bool) :
    let base := re + if both then ps else 0
    let first := base/2 + (if odd then 0 else base%2) + if both then 0 else ps
    let second := base/2 + if odd then base%2 else 0
    Property.installments re ps odd both = (first,second) := by
  cases odd <;> cases both <;> simp [Property.installments] <;> omega

-- Machine-prepared replacement is permissive. The authorized
-- local board adjustments are mandatory on that replacement.
def otherRollOK (machine separate includesAdjustments : Bool) :=
  !separate || (machine && includesAdjustments)

theorem replacement (machine includesAdjustments : Bool) :
    otherRollOK machine true includesAdjustments = true ↔ machine ∧ includesAdjustments := by
  simp [otherRollOK]
end TaxLaw.CountyCharge
