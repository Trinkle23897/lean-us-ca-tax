import TaxLaw.StatutoryCheck
import TaxLaw.PreparerDuties
import California.Nominal

namespace TaxLaw.CheckPreparerCharges
open Lean StatutoryCheck
open California (Date)

structure Registration where
  requiredAndMissed : Bool
  first : Bool
  providedProofDaysFromMail : Option Nat
  reasonableCause : Bool
  willfulNeglect : Bool
  budgetFunded : Bool
  initialAgreement : Bool
  annualAgreement : Bool
  receivedFirstYearCosts : Bool
  deriving Repr, ToJson, FromJson

def charge (r : Registration) :=
  let funded := r.budgetFunded || (r.initialAgreement && r.annualAgreement && r.receivedFirstYearCosts)
  let cause := r.reasonableCause && !r.willfulNeglect
  if !r.requiredAndMissed then 0 else Preparers.registration funded r.first cause
    (r.providedProofDaysFromMail.any (· ≤ 90))

def RegistrationFee (r : Registration) (n : Nat) :=
  let impose := r.requiredAndMissed ∧
    (r.budgetFunded ∨ (r.initialAgreement ∧ r.annualAgreement ∧ r.receivedFirstYearCosts)) ∧
    (¬r.reasonableCause ∨ r.willfulNeglect)
  let waived := ∃ d, r.providedProofDaysFromMail = some d ∧ d < 91
  ((¬impose ∨ (r.first ∧ waived)) ∧ n = 0) ∨
    (impose ∧ ((r.first ∧ ¬waived ∧ n = 2500) ∨ (¬r.first ∧ n = 5000)))

theorem first_waiver (r : Registration) (v : Nat) : charge r = v ↔ RegistrationFee r v := by
  cases h : r.providedProofDaysFromMail <;> simp [charge,Preparers.registration,RegistrationFee,h] <;> grind

structure Annual where
  registry : Registration
  copyViolations : Nat
  identifierViolations : Nat
  retentionViolations : Nat
  diligenceViolations : Nat
  deriving Repr, ToJson, FromJson

structure Bill where
  register : Nat
  documents : Nat
  benefits : Nat
  total : Nat
  deriving Repr, ToJson, DecidableEq

def ordinaryCharge (k : Preparers.Duty) (n : Nat) := (Preparers.fee false ⟨k,n⟩).getD 0

def assess (p : Annual) : Outcome Bill :=
  let registration := charge p.registry
  let records := ordinaryCharge .copy p.copyViolations + ordinaryCharge .identification p.identifierViolations +
     ordinaryCharge .retain p.retentionViolations
  let benefits := ordinaryCharge .diligence p.diligenceViolations
  .ordinary ⟨registration,records,benefits,registration+records+benefits⟩

def NoIndex (p : Annual) (y : Outcome Bill) :=
  let fees := 50 * (min p.copyViolations 500 + min p.identifierViolations 500 + min p.retentionViolations 500)
  let benefit := 500*p.diligenceViolations
  ∃ n, RegistrationFee p.registry n ∧ y = .ordinary ⟨n,fees,benefit,n+fees+benefit⟩

theorem calendar_caps (p : Annual) (y : Outcome Bill) : assess p = y ↔ NoIndex p y := by
  have perCategory (a b c : Nat) :
      min 25000 (a*50)+min 25000 (b*50)+min 25000 (c*50) = 50*(min a 500 + min b 500 + min c 500) := by omega
  simp [assess,ordinaryCharge,Preparers.fee,NoIndex,←first_waiver,perCategory,Nat.mul_comm 500]
  exact eq_comm

def initial : Registration := ⟨true,true,some 90,false,false,false,true,true,true⟩
def preparer := rule NoIndex assess calendar_caps ⟨initial,505,1,2,1⟩
theorem ninety_days :
    charge initial = 0 ∧ charge {initial with first := false} = 5000 ∧
    charge {initial with providedProofDaysFromMail := some 91} = 2500 := by decide +kernel

inductive Delay where
  | firstThirtyDays | nextThroughSixMonths | overSixMonths
  deriving Repr, ToJson, FromJson

structure Closing where
  required : Date
  filed : Date
  reasonableCauseAndNoWillfulNeglect : Bool
  deriving Repr, ToJson, FromJson

def interval (x : Closing) : Delay :=
  if x.filed.stamp ≤ (California.Statute.plusDays 30 x.required).stamp then .firstThirtyDays
  else if x.filed.stamp ≤ (ISO.afterMonths x.required 6).stamp then .nextThroughSixMonths
  else .overSixMonths

def dollars (newer : Bool) : Delay → Nat
  | .firstThirtyDays => if newer then 60 else 40
  | .nextThroughSixMonths => if newer then 130 else 80
  | .overSixMonths => if newer then 340 else 130

structure Penalty where
  byYearRequired19183h : Nat
  byYearFiledIn1016 : Nat
  reconcileDates : Bool
  deriving Repr, ToJson, DecidableEq

private def gap : Outcome Penalty := .needs "Check the due date and actual filing date for Form 593."

def supported (x : Closing) := x.filed.valid && x.required.valid &&
  2025 ≤ x.required.year && x.required.year ≤ 2026 && 2025 ≤ x.filed.year && x.filed.year ≤ 2026

def compare (x : Closing) : Outcome Penalty :=
  if !supported x then gap
  else if x.filed.stamp ≤ x.required.stamp || x.reasonableCauseAndNoWillfulNeglect then .ordinary ⟨0,0,false⟩
  else
    let a := dollars (x.required.year == 2026) (interval x)
    let b := dollars (x.filed.year == 2026) (interval x)
    if a == b then .ordinary ⟨a,b,false⟩ else .special ⟨a,b,true⟩

def Rates : Delay → Nat × Nat
  | .firstThirtyDays => (40,60)
  | .nextThroughSixMonths => (80,130)
  | .overSixMonths => (130,340)

def Year (x : Closing) (y : Outcome Penalty) :=
  let late := x.required.stamp < x.filed.stamp ∧ ¬x.reasonableCauseAndNoWillfulNeglect
  let select (d : Date) := if d.year = 2026 then (Rates (interval x)).2 else (Rates (interval x)).1
  let a := select x.required
  let b := select x.filed
  (¬supported x ∧ y = gap) ∨ (supported x ∧
    ((¬late ∧ y = .ordinary ⟨0,0,false⟩) ∨ (late ∧
      ((a = b ∧ y = .ordinary ⟨a,b,false⟩) ∨ (a ≠ b ∧ y = .special ⟨a,b,true⟩)))))

theorem two_calendars (x : Closing) (v : Outcome Penalty) : compare x = v ↔ Year x v := by
  have select (d : Date) (w : Delay) : dollars (d.year == 2026) w =
      if d.year = 2026 then (Rates w).2 else (Rates w).1 := by
    cases w <;> simp [dollars,Rates]
  simp [compare,Year,select]
  grind

def realEstate := rule Year compare two_calendars ⟨⟨2025,12,22⟩,⟨2026,1,7⟩,false⟩
end TaxLaw.CheckPreparerCharges
