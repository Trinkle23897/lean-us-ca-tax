import TaxLaw.AnnuityAdditions
namespace TaxLaw.ReceiptsLaw
open Lean
open California
-- One separately allocated distribution after the required plan,
-- taxable-basis and other facts have been resolved. For the two
-- new dollar caps below use a fully taxable distribution. The
-- resulting amount is exempt from §72(t)(1), not gross income.
inductive Reason where
 | dividend404k | phasedAnnuity | netIncome408d4 | pensionLinked402A
 | reserve (iraOrListedElectiveDeferral reserveMember : Bool) (called onDutyThrough : Date)
      (durationCalledDays : Option Nat)
 | victim (coveredPlanAndPartner : Bool) (incident : Date) (vested used : Nat)
 | longTermCare (eligible401a39 spouseCovered joint : Bool)
 deriving Repr,ToJson,FromJson
structure PlanItem where
 day : Date
 paid : Nat
 why : Reason
 deriving Repr,ToJson,FromJson
def exemption (q : PlanItem) : Option Nat :=
 if !q.day.valid2025 then none else
 match q.why with
 | .dividend404k | .phasedAnnuity | .netIncome408d4 | .pensionLinked402A => some q.paid
 | .reserve source member call active duration =>
   if !call.valid || !active.valid || active.stamp < call.stamp then none else
   some (if source && member && call.stamp > 20010911 && call.stamp ≤ q.day.stamp &&
     q.day.stamp ≤ active.stamp && duration.getD 180 ≥ 180 then q.paid else 0)
 | .victim covered incident vested used =>
   let last := ISO.afterMonths incident 12
   if !incident.valid || !last.valid || vested%2 != 0 then none else
   some (if covered && incident.stamp ≤ q.day.stamp && q.day.stamp < last.stamp
     then min q.paid (min 10300 (vested/2) - used) else 0)
 | .longTermCare ok spouse joint =>
   some (if q.day.stamp > 20251229 && ok && (!spouse || joint) then q.paid else 0)
def Exceptions (q : PlanItem) (e : Nat) : Prop :=
 q.day.valid2025 ∧ e≤q.paid ∧
 match q.why with
 | .reserve source member call active duration =>
   call.valid ∧ active.valid ∧ active.stamp ≥ call.stamp ∧
   (if call.stamp > 20010911 ∧ source ∧ member ∧ call.stamp ≤ q.day.stamp ∧
     q.day.stamp ≤ active.stamp ∧ 179 < duration.getD 180 then e=q.paid else e=0)
 | .victim covered incident vested used =>
   let last := ISO.afterMonths incident 12
   incident.valid ∧ last.valid ∧ vested%2=0 ∧
   (if incident.stamp ≤ q.day.stamp ∧ q.day.stamp < last.stamp ∧ covered then
    e=min (min (10300-used) (vested/2-used)) q.paid else e=0)
 | .longTermCare ok spouse joint =>
   if q.day.stamp≥20251230 ∧ ok ∧ (spouse → joint) then e=q.paid else e=0
 | _ => e=q.paid
theorem eligible_portion (q : PlanItem) (n : Nat) :
  exemption q = some n ↔ Exceptions q n := by
  cases h : q.why <;> simp [exemption,Exceptions,h] <;> grind
def insuranceDay (day : Nat) (joint : Bool) : PlanItem :=
 ⟨⟨2025,12,day⟩,1300,.longTermCare true true joint⟩
def repayDay : PlanItem := ⟨⟨2025,1,2⟩,11000,.victim true ⟨2024,11,18⟩ 50000 1200⟩
def reserve (n : Nat) : PlanItem :=
 ⟨⟨2025,7,8⟩,8600,.reserve true true ⟨2025,5,1⟩ ⟨2025,11,1⟩ (some n)⟩
end TaxLaw.ReceiptsLaw
