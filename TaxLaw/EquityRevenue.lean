import TaxLaw.EquityElection
namespace TaxLaw.ReceiptsLaw
open Lean
open California
-- Deferral query starts with an effective election on qualifying
-- stock. Preserve the value at the original §83(a) trigger. No
-- estimate of a future date earlier than the fifth anniversary.
def completeRecord (f : Frozen) :=
 let x := f.whenChosen
 f.asOf.valid && x.filed.stamp≤f.asOf.stamp && (fifth f).valid &&
    (events f).all (fun d => d.valid && d.stamp ≥ x.trigger.stamp && d.stamp ≤ f.asOf.stamp) &&
    [f.firstExcluded,f.publicTrading,f.validRevocation].all
       (fun a => a.all (fun d => x.filed.stamp ≤ d.stamp))
def equityEntry (f : Frozen) : Option (Nat × Option Nat) :=
 if sectionI f.whenChosen == some (true,true) && completeRecord f then
   some (f.valueAtTrigger-f.pricePaid, if first f≤f.asOf.stamp then some (first f) else none)
 else none
def TaxDay (f : Frozen) (v : Nat × Option Nat) : Prop :=
 Chosen83 f.whenChosen (true,true) ∧ completeRecord f ∧ v.1=f.valueAtTrigger-f.pricePaid ∧
 ∃ d, (d=(fifth f).stamp ∨ d ∈ (events f).map Date.stamp) ∧ d≤(fifth f).stamp ∧
   (∀ e ∈ events f, d≤e.stamp) ∧
   (if d>f.asOf.stamp then v.2=none else v.2=some d)
theorem amount_at_trigger (f : Frozen) (v : Nat × Option Nat) :
 equityEntry f = some v ↔ TaxDay f v := by
 have p (d : Nat) := first_of_five f d
 have q : (∃ d, (d=(fifth f).stamp ∨ d ∈ (events f).map Date.stamp) ∧ d≤(fifth f).stamp ∧
   (∀ e ∈ events f, d≤e.stamp) ∧
   (if d>f.asOf.stamp then v.2=none else v.2=some d)) ↔
  (if first f>f.asOf.stamp then v.2=none else v.2=some (first f)) := by
   constructor
   · rintro ⟨d,a,b,c,h⟩
     rw [(p d).mpr ⟨a,b,c⟩]
     exact h
   · intro h
     obtain ⟨a,b,c⟩ := (p (first f)).mp rfl
     exact ⟨first f,a,b,c,h⟩
 simp only [TaxDay,←all_conditions,q]
 cases v;simp [equityEntry];grind
-- At or reasonably before the original trigger, the corporation
-- must certify and give all specified information. Failure to
-- comply is a distinct issue from qualification of the stock.
structure Notification where
 requiredForQualifiedTransfer : Bool
 timely : Bool
 certifiesQualifiedStock : Bool
 possibleDeferral : Bool
 inclusionAtTriggerValueDespiteDecline : Bool
 withholding3401i3402t : Bool
 employeeResponsibilities : Bool
 deriving Repr,ToJson,FromJson
def failsToNotify (x : Notification) :=
 x.requiredForQualifiedTransfer && !(x.timely && x.certifiesQualifiedStock &&
    x.possibleDeferral && x.inclusionAtTriggerValueDespiteDecline &&
    x.withholding3401i3402t && x.employeeResponsibilities)
theorem notice_duty (x : Notification) (v : Bool) :
 some (failsToNotify x) = some v ↔
 (v = false ↔ (x.requiredForQualifiedTransfer → x.timely ∧ x.certifiesQualifiedStock ∧
    x.possibleDeferral ∧ x.inclusionAtTriggerValueDespiteDecline ∧
    x.withholding3401i3402t ∧ x.employeeResponsibilities)) := by
 simp [failsToNotify];grind
def deferral (endEarly : Bool) : Frozen :=
 ⟨recordGrant,47000,10000,none,none,if endEarly then some ⟨2025,7,16⟩ else none,none,⟨2025,12,31⟩⟩
end TaxLaw.ReceiptsLaw
