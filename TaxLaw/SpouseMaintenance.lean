import TaxLaw.SpecialBenefits
namespace TaxLaw.ReceiptsLaw
open Lean
open Alimony
deriving instance DecidableEq for Effect
-- Post-1986 instruments. The date test can compare 2026. Annual
-- dollar amounts below are still restricted to tax year 2025.
structure Agreement where
   instrument : Instrument
   paid : Payment
   excludedTrust682 : Bool
   deriving Repr,ToJson,FromJson
def timeline (x : Agreement) :=
  let a := x.instrument
  a.executed.valid && x.paid.day.valid && 1987 ≤ a.executed.year &&
  x.paid.day.year ≤ 2026 && a.executed.stamp ≤ x.paid.day.stamp &&
  a.revisions.all (fun r => r.modified.valid && a.executed.stamp ≤ r.modified.stamp)
def Continues (ca : Bool) (a : Instrument) (p : Payment) : Prop :=
   let last := if ca then 20251231 else 20181231
   a.executed.stamp ≤ p.day.stamp ∧ a.executed.stamp ≤ last ∧
   ∀ r ∈ a.revisions, last < r.modified.stamp → r.modified.stamp ≤ p.day.stamp →
     (if ca then ¬r.expresslyElectCalifornia else ¬r.expresslyElectFederal)
def Conditions (a : Instrument) (p : Payment) : Prop :=
   a.document ≠ .other ∧ p.toOrForSpouseOrFormerSpouse ∧ ¬p.excludedByDesignation ∧
    (p.legallySeparatedByDecree → ¬p.sameHousehold) ∧
    ¬p.liabilityOrSubstituteAfterDeath ∧ ¬p.filingJointWithRecipient
theorem dates_and_terms (a : Instrument) (ca : Bool) (p : Payment) :
    (eligible a.document p && old a ca p.day) ↔ Continues ca a p ∧ Conditions a p := by
  cases ca <;> simp [eligible,old,cutoff,elected,Continues,Conditions] <;> grind
-- §215(d) disallows a deduction for amounts removed by former
-- §682. This calculation does not determine §682 trust income.
def regularPayment (payer ca : Bool) (q : Agreement) : Option Nat :=
  if !timeline q || (q.excludedTrust682 && !payer) then none else
   some (if q.excludedTrust682 then 0 else taxable q.instrument ca q.paid)
def IncludibleMaintenance (payer ca : Bool) (q : Agreement) (n : Nat) : Prop :=
   let a := q.instrument
   let p := q.paid
   timeline q ∧ (q.excludedTrust682 → payer) ∧
   ((Continues ca a p ∧ Conditions a p ∧ ¬q.excludedTrust682 ∧
      n + min p.cash (p.fixedChildDue+p.additionalChildReduction) = p.cash) ∨
     ((¬Continues ca a p ∨ ¬Conditions a p ∨ q.excludedTrust682) ∧ n = 0))
theorem payer_and_payee (payer ca : Bool) (q : Agreement) (n : Nat) :
    regularPayment payer ca q = some n ↔ IncludibleMaintenance payer ca q n := by
  have h := dates_and_terms q.instrument ca q.paid
  have d := (priority_children q.paid).1
  simp [IncludibleMaintenance,regularPayment,taxable]
  grind
def paysUnder (year : Nat) : Agreement :=
  ⟨⟨⟨year,12,31⟩,.decreeOrIncident,[]⟩,{day:=⟨2025,12,31⟩,cash:=12000,fixedChildDue:=2000},false⟩
end TaxLaw.ReceiptsLaw
