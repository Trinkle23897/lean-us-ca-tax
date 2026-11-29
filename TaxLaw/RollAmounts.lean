import TaxLaw.LienValues
namespace TaxLaw.RealLaw
open Lean
open CountyCharge (Debt)
open California (Date)
-- Scope: secured county roll with local rates and any other
-- authority verified. Distinguish explicit §93(c) from alternative
-- authorization, e.g. qualifying school-bond indebtedness.
def voted (x : Debt) := CountyCharge.permitted93c x
theorem scope_of_extra_debt (x : Debt) (b : Bool) :
    some (voted x) = some b ↔
      (b = true ↔ x.voterApproval.stamp > 19860604 ∧ x.debtApprovedByVoters ∧
        x.bondedAcquisitionOrImprovement ∧ 0 < x.ballotsOnProposition ∧
        x.affirmative ≤ x.ballotsOnProposition ∧ 3*x.affirmative ≥ 2*x.ballotsOnProposition) := by
  simp [voted,CountyCharge.permitted93c,CountyCharge.qualifiesBond,CountyCharge.consent]; grind
def adValoremRate (r : Nat) : Option Nat :=
  if r = 100 then some 10000 else if r = 25 then some 40000 else none
theorem equivalent_rate (ratio n : Nat) :
    adValoremRate ratio = some n ↔ (ratio = 100 ∨ ratio = 25) ∧ ratio*n=1000000 := by
  unfold adValoremRate
  split <;> (try split) <;> simp_all <;> omega

structure Election where
  order : Option CountyCharge.Resolution
  firstYear : Nat
  deriving ToJson,FromJson,Repr
def binding (x : Election) := CountyCharge.binding x.order x.firstYear
theorem local_resolution (x : Election) (b : Bool) :
    some (binding x) = some b ↔ (b = true ↔ ∃ a, x.order = some a ∧
    a.firstAssessmentYear ≤ x.firstYear ∧ a.passedBeforeFirstYearDeadline ∧ a.supersededForThisYear = false) := by
  rw [←CountyCharge.valid_order]
  unfold binding
  cases CountyCharge.binding x.order x.firstYear <;> simp
structure Entry where
  taxableCents : Nat
  ratePPM : Nat
  discardOddCent : Bool
  deriving ToJson,FromJson,Repr
def collected (v : Entry) := CountyCharge.truncate v.discardOddCent v.taxableCents v.ratePPM
theorem cent_precision (v : Entry) (c : Nat) :
    some (collected v) = some c ↔
      let n := v.taxableCents*v.ratePPM
      1000000*c ≤ n ∧ (if v.discardOddCent then c%2=0 ∧ n<1000000*(c+2)
                           else n<1000000*(c+1)) := by
  simp only [collected,CountyCharge.truncate,LevyAuthority.localCents,LevyAuthority.rollCents,
             Option.some.injEq]
  cases v.discardOddCent <;> simp <;> omega
structure Amounts where
  realTaxAndEligibleChargesCents : Nat
  personalTaxCents : Nat
  oddToSecond : Bool
  deriving ToJson,FromJson,Repr
def installment (join second : Bool) (x : Amounts) :=
  let (a,b) := California.Property.installments x.realTaxAndEligibleChargesCents x.personalTaxCents
                  x.oddToSecond join
  (Secured.dueDate second,if second then b else a)
def AmountDue (join second : Bool) (x : Amounts) (v : Date × Nat) : Prop :=
  let divided := x.realTaxAndEligibleChargesCents + if join then x.personalTaxCents else 0
  let undivided := if join || second then 0 else x.personalTaxCents
  v.1 = (if second then ⟨2026,2,1⟩ else ⟨2025,11,1⟩) ∧
  v.2 = undivided + divided/2 + (if second = x.oddToSecond then divided%2 else 0)
theorem round_installments (join second : Bool) (x : Amounts) (v : Date × Nat) :
    some (installment join second x) = some v ↔ AmountDue join second x v := by
  cases v
  simp only [installment,AmountDue,Secured.dueDate,CountyCharge.odd_installment]
  cases join <;> cases second <;> cases x.oddToSecond <;> simp [eq_comm] <;> omega
-- Within the current collection window, test only whether an
-- outstanding tax prevents separate acceptance of the second half.
structure Previous where
  firstPaid : Bool
  overdueEarlierYear : Bool
  deriving ToJson,FromJson,Repr
def acceptSecond (x : Previous) := x.firstPaid
theorem previous_not_a_bar (x : Previous) (b : Bool) :
    some (acceptSecond x) = some b ↔
    b = x.firstPaid ∧ ∀ past, acceptSecond {x with overdueEarlierYear := past} = b := by
  simp [acceptSecond,eq_comm]
end TaxLaw.RealLaw
