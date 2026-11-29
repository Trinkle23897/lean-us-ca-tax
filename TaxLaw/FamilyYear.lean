import TaxLaw.Kin

namespace TaxLaw.PersonalCredit
open Lean

-- Invalid claims, one history per CREDIT and jurisdiction. Years
-- are the bases of the applicable windows after resolving finality,
-- filing chronology and agency notice. See Recertification.lean.
structure Denied where
  fraud : Option Nat
  recklessNotFraud : Option Nat
  earlierDeficiencyProceedings : Bool
  requiredEligibilityProofProvided : Bool
  deriving Repr, FromJson, ToJson

def stillBarred (limit y v : Nat) := v < y && y ≤ v+limit
def disallowed (y : Nat) (s : Denied) :=
  s.fraud.any (stillBarred 10 y) || s.recklessNotFraud.any (stillBarred 2 y) ||
    (s.earlierDeficiencyProceedings && !s.requiredEligibilityProofProvided)

end TaxLaw.PersonalCredit

namespace TaxLaw.FilingCredit
open Kin PersonalCredit Lean TaxCode.Individual

/-- No actual identifying numbers. 'timely' includes the return listing,
    work eligibility where required and validity (not expired or revoked).
    A timely application resulting in issuance counts under i8812 for an
    ITIN/ATIN. A pending or unsuccessful application is insufficient. -/
inductive Number where
  | timely (kind : Identification)
  | timelyITINRequestGrantedAfterDeadline
  | timelyATINRequestGrantedAfterDeadline
  | noTimelyNumber
  deriving Repr, DecidableEq, ToJson, FromJson

def Number.strictWork (n : Number) := n == .timely .employmentSSN
def Number.work (n : Number) : Bool :=
  match n with | .timely k => k.works32 | _ => false
def Number.filerTIN : Number → Bool
  | .timely .atin | .timelyATINRequestGrantedAfterDeadline | .noTimelyNumber => false
  | _ => true
def Number.dependentTIN (n : Number) := n != .noTimelyNumber
def Number.state : Number → Bool
  | .timely k => k.accepted3514
  | _ => false

def ctcFiler (h : Number) (s : Option Number) :=
  h.filerTIN && s.all Number.filerTIN && (h.strictWork || s.any Number.strictWork)

def odcFiler (h : Number) (s : Option Number) :=
  h.filerTIN && s.all Number.filerTIN

def eitcFiler (h : Number) (s : Option Number) :=
  h.work && s.all Number.work

def caFiler (h : Number) (s : Option Number) :=
  h.state && s.all Number.state

theorem one_or_both (h s : Number) :
    (ctcFiler h (some s) = true ↔
      h.filerTIN ∧ s.filerTIN ∧ (h.strictWork ∨ s.strictWork)) ∧
    (eitcFiler h (some s) = true ↔ h.work ∧ s.work) ∧
    (caFiler h (some s) = true ↔ h.state ∧ s.state) := by
  simp [ctcFiler,eitcFiler,caFiler,and_assoc]

theorem strict_issuance :
    let id := Number.timely .issuedOnDeadline
    (ctcFiler id none,odcFiler id none,eitcFiler id none,caFiler id none) =
      (false,true,true,true) := by decide

-- Apply all-or-none elections PER recipient. Military pay excludable
-- under §112 enters Schedule 8812 even when declined for §32.
-- These amounts are *absent* from base taxable income and both earned
-- amounts. The gross wages, loss tests and payroll bases remain separate.
structure ExcludedPay where
  combat112 : Nat := 0
  qualifiedWaiver : Nat := 0
  combatFederalEIC : Bool := false
  combat3514 : Bool := false
  waiverFederal : Bool := false
  waiver3514 : Bool := false
  deriving Repr, DecidableEq, ToJson, FromJson

def useAll (yes : Bool) (n : Nat) := if yes then n else 0
def ExcludedPay.eic (w : ExcludedPay) :=
  useAll w.combatFederalEIC w.combat112 + useAll w.waiverFederal w.qualifiedWaiver
def ExcludedPay.actc (w : ExcludedPay) :=
  w.combat112 + useAll w.waiverFederal w.qualifiedWaiver
def ExcludedPay.ca (w : ExcludedPay) :=
  useAll w.combat3514 w.combat112 + useAll w.waiver3514 w.qualifiedWaiver

theorem all_or_none (yes : Bool) (n : Nat) :
    useAll yes n = 0 ∨ useAll yes n = n := by cases yes <;> simp [useAll]

theorem combat_option (w : ExcludedPay) :
    w.actc = w.eic + useAll (!w.combatFederalEIC) w.combat112 := by
  cases h : w.combatFederalEIC <;> simp [ExcludedPay.actc,ExcludedPay.eic,useAll,h,Nat.add_comm]

theorem independent_elections (w : ExcludedPay) (a b : Bool) :
    let s := {w with combat3514 := a, waiver3514 := b}
    (s.eic,s.actc) = (w.eic,w.actc) ∧
      ({w with combatFederalEIC := a,waiverFederal := b}).ca = w.ca := ⟨rfl,rfl⟩

structure Recipient where
  id : Number
  pay : ExcludedPay := {}
  deriving Repr, ToJson, FromJson

structure Details where
  head : Recipient
  spouse : Option Recipient
  childHistory : Denied
  federalEarnedHistory : Denied
  stateEarnedHistory : Denied
  verifiedDisjointExcludedPaymentsIdsAndFullYear : Bool
  deriving Repr, ToJson, FromJson

def Details.total (x : Details) (f : ExcludedPay → Nat) :=
  f x.head.pay + (x.spouse.map (fun s => f s.pay)).getD 0

def Details.admitODC (x : Details) :=
  !disallowed 2025 x.childHistory && odcFiler x.head.id (x.spouse.map Recipient.id)
def Details.admitCTC (x : Details) :=
  !disallowed 2025 x.childHistory && ctcFiler x.head.id (x.spouse.map Recipient.id)
def Details.admitEIC (x : Details) :=
  !disallowed 2025 x.federalEarnedHistory && eitcFiler x.head.id (x.spouse.map Recipient.id)
def Details.admit3514 (x : Details) :=
  !disallowed 2025 x.stateEarnedHistory && caFiler x.head.id (x.spouse.map Recipient.id)

def validHistory (d : Denied) :=
  d.fraud.all (fun y => 0 < y && y ≤ 2025) &&
  d.recklessNotFraud.all (fun y => 0 < y && y ≤ 2025)

def validate (x : Details) (f : Filing) (headWork spouseWork caClaim : Bool) : Except String Unit := do
  if !x.verifiedDisjointExcludedPaymentsIdsAndFullYear ||
      ![x.childHistory,x.federalEarnedHistory,x.stateEarnedHistory].all validHistory then
    throw "Verify final denial years, full calendar year, qualified excluded payments, TINs and independent payroll/loss inputs"
  if (f == .mfj) != x.spouse.isSome || headWork != x.head.id.work ||
      x.spouse.any (fun p => p.id.work != spouseWork) then
    throw "Reconcile the number of spouses and the employment SSN declarations"
  let invalid := fun n =>
    n == Number.timely .atin || n == .timelyATINRequestGrantedAfterDeadline ||
      (caClaim && n == .timelyITINRequestGrantedAfterDeadline)
  if invalid x.head.id || x.spouse.any (fun p => invalid p.id) then
    throw "An adult cannot use an ATIN. Verify California timing if an ITIN was issued after the deadline"

def stateClaim (foreign : Bool) (d : Option Details) (e : Option California.EarnedClaim) :=
  if foreign then none else match d with
  | none => e
  | some x => if x.admit3514 then
      e.map (fun w => {w with earned := w.earned+x.total ExcludedPay.ca}) else none

theorem separate_agencies (x : Details) (d : Denied) :
    let y := {x with federalEarnedHistory := d}
    (y.admitCTC,y.admitODC,y.admit3514) = (x.admitCTC,x.admitODC,x.admit3514) := rfl

theorem child_bar (x : Details) (denied : disallowed 2025 x.childHistory) :
    x.admitCTC = false ∧ x.admitODC = false := by
  simp [Details.admitCTC,Details.admitODC,denied]

theorem no_state_on_2555 (d : Option Details) (e : Option California.EarnedClaim) :
    stateClaim true d e = none := rfl

end TaxLaw.FilingCredit
