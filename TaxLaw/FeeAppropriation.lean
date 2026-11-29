import TaxLaw.RecordedDebt
namespace TaxLaw.EnforcementFee
open Lean
open SourceReading
open California (Date)

inductive Class where
  | individual | partnership | partnershipLLC | fiduciary | corporation | corporateLLC | unresolved
  deriving Repr, DecidableEq, FromJson, ToJson

inductive Column where | a | b
  deriving Repr, DecidableEq, ToJson

def group : Class → Option Column
  | .individual | .partnership | .partnershipLLC | .fiduciary => some .a
  | .corporation | .corporateLLC => some .b
  | .unresolved => none

structure Amounts where
  collection : Nat
  filing : Nat
  deriving DecidableEq,Repr,ToJson

def printed : Column → Amounts
  | .a => ⟨88,51⟩
  | .b => ⟨166,119⟩

-- Item 7730-001-0001 provisions 3 and 4. Computed in whole dollars.
-- FY 2024–25 AB 157 §93, 2025–26 AB 102 §217, 2026–27 AB 113 §216.
def budget : Nat → Column → Option Amounts
  | 2024,.a => some ⟨362,121⟩ | 2024,.b => some ⟨292,93⟩
  | 2025,.a => some ⟨362,131⟩ | 2025,.b => some ⟨292,116⟩
  | 2026,.a => some ⟨362,143⟩ | 2026,.b => some ⟨292,122⟩
  | _,_ => none

def fiscal (d : Date) := if d.month < 7 then d.year - 1 else d.year

def periodRequiresBudget (date : Date) := date.valid && fiscal date ≥ 1993

/-- Classify by imposition, even if the return/delinquency or demand
    arose during another fiscal year. No statutory-print fallback. -/
def applicable (kind : Class) (date : Date) : Option Amounts :=
  if periodRequiresBudget date then (group kind).bind (budget (fiscal date)) else none

theorem missing_budget_no_assessment (kind : Class) (d : Date)
    (notSupplied : ∀ c, budget (fiscal d) c = none) : applicable kind d = none := by
  unfold applicable; cases group kind <;> simp [notSupplied]

theorem mailing_does_not_set_amount (kind : Class) (first second : Date)
    (ok : first.valid && second.valid) (eq : fiscal first = fiscal second) :
    applicable kind first = applicable kind second := by
  simp only [Bool.and_eq_true] at ok
  simp [applicable,periodRequiresBudget,ok.1,ok.2,eq]

theorem llc_classification (d : Date) :
    applicable .partnershipLLC d = applicable .individual d ∧
    applicable .corporateLLC d = applicable .corporation d ∧
    applicable .unresolved d = none := by simp [applicable,group]

theorem july_changes :
    applicable .individual ⟨2025,6,30⟩ = some ⟨362,121⟩ ∧
    applicable .individual ⟨2025,7,1⟩ = some ⟨362,131⟩ ∧
    applicable .corporation ⟨2026,6,30⟩ = some ⟨292,116⟩ ∧
    applicable .corporation ⟨2026,7,1⟩ = some ⟨292,122⟩ := by decide +kernel

inductive Part where
  | pit10 | administration | corporate11 | health32 | government25 | other
  deriving FromJson, ToJson, DecidableEq, Repr

def collectionPart (p : Part) := p != .other
def filingPart (p : Part) := p == .pit10 || p == .corporate11 || p == .administration

theorem different_liabilities (p : Part) :
    (filingPart p → collectionPart p) ∧
    (p = .health32 ∨ p = .government25 → collectionPart p ∧ ¬filingPart p) := by
  cases p <;> simp [filingPart,collectionPart]

def operativeMail (sent : Date) := sent.valid && sent.stamp ≥ 19920915

-- Subdivision (f) is historical. Measure unique obligations collected
-- or accrued through the cutoff without counting paid accruals twice.
def reimbursement (fees : List (Date × Nat)) :=
  (fees.map (fun (d,n) => if d.valid && d.stamp ≤ 19930630 then n else 0)).sum

def controller (ftbRecorded : List (Date × Nat)) :=
  let value := reimbursement ftbRecorded
  (value,value,1992) -- notice to Controller, transfer to FTB, appropriation FY

theorem no_later_appropriation (rows : List (Date × Nat)) (d : Date) (n : Nat)
    (late : 19930630 < d.stamp) :
    controller ((d,n)::rows) = controller rows := by simp [controller,reimbursement,Nat.not_le.mpr late]
end TaxLaw.EnforcementFee
