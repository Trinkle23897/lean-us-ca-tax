import TaxLaw.StatutoryCheck
import TaxLaw.Procedure

namespace TaxLaw.CheckFederalShortWorthlessness
open Lean StatutoryCheck

open California (Date)

-- Use events through asOf. A later valid notification or return can
-- change the earlier date. §1233(h)(2) supplies a floor, not a cap
-- on a longer assessment period under other law.
structure Notice where
  taxpayerNotification : Option Date
  returnFiled : Option Date
  asOf : Date
  deriving Repr, ToJson, FromJson

def Notice.valid (w : Date) (n : Notice) :=
  n.asOf.valid && w.stamp ≤ n.asOf.stamp &&
    [n.taxpayerNotification,n.returnFiled].all (fun u =>
      u.all (fun x => x.valid && w.stamp ≤ x.stamp && x.stamp ≤ n.asOf.stamp))

structure Limitation where
  noEarlierThanOnRecord : Option Date
  assessmentDespiteOtherBarsAsOf : Bool
  deriving Repr, DecidableEq, ToJson

def measure (n : Notice) : Limitation :=
  let a := n.taxpayerNotification.map (fun d => Procedure.months d 36)
  let b := n.returnFiled.map (fun d => Procedure.months d 72)
  let early := match a,b with
    | none,x | x,none => x
    | some i,some j => if j.stamp < i.stamp then b else a
  ⟨early,early.all (fun d => n.asOf.stamp < d.stamp)⟩

def interim (n : Notice) : Limitation :=
  let a := n.taxpayerNotification.map (fun d => Procedure.months d 36)
  let b := n.returnFiled.map (fun d => Procedure.months d 72)
  let active := a.all (fun d => d.stamp > n.asOf.stamp) && b.all (fun d => d.stamp > n.asOf.stamp)
  let cutoff := a.filter (fun d => b.all (fun t => t.stamp ≥ d.stamp)) |>.orElse fun _ => b
  ⟨cutoff,active⟩

theorem earlier_deadline (n : Notice) : measure n = interim n := by
  cases n with
  | mk a b asOf => cases a <;> cases b <;> simp [measure,interim,Option.filter] <;> grind

-- h(1) extends to other instruments only under prescribed regulations.
-- A direct short becoming substantially worthless is an operative
-- event even when legal delivery will occur in a later year.
structure Event where
  day : Date
  openWhenWorthlessIfSameDay : Bool
  hypotheticalReceiptsCents : Nat
  hypotheticalCoverCostCents : Nat
  deliveredCapitalIfClosed : Bool
  heldFromIfClosed : Date
  assessment : Notice
  deriving Repr, ToJson, FromJson

def Event.before (e : Event) (closing : Option Date) :=
  closing.all (fun d => e.day.stamp < d.stamp || (e.day == d && e.openWhenWorthlessIfSameDay))

def Event.valid (opened : Date) (e : Event) :=
  e.day.valid && opened.stamp ≤ e.day.stamp && e.heldFromIfClosed.valid &&
    e.heldFromIfClosed.stamp ≤ e.day.stamp && e.assessment.valid e.day

def gain (e : Event) := e.hypotheticalReceiptsCents - e.hypotheticalCoverCostCents

theorem no_deemed_loss (e : Event) :
    (gain e : Int) = max 0 ((e.hypotheticalReceiptsCents:Int)-e.hypotheticalCoverCostCents) := by
  simp only [gain]
  omega

theorem limitation_floor :
    measure ⟨some ⟨2027,9,30⟩,some ⟨2026,4,1⟩,⟨2030,9,29⟩⟩ = ⟨some ⟨2030,9,30⟩,true⟩ ∧
    measure ⟨some ⟨2030,1,2⟩,some ⟨2026,4,1⟩,⟨2032,4,1⟩⟩ = ⟨some ⟨2032,4,1⟩,false⟩ := by decide +kernel

end TaxLaw.CheckFederalShortWorthlessness
