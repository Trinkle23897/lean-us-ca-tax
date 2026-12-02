import California.Combined

namespace TaxLaw.Wages
open TaxCode.Individual Lean

/-- Ordinary wages, one employer for each spouse. No railroad pay, excess
    withholding or separately taxed tips. Box 5 may differ from box 1. -/
structure W2 where
  oasdi : Nat
  medicare : Nat
  deriving ToJson, FromJson, Repr, DecidableEq

structure Earners where
  first : W2
  spouse : W2
  deriving ToJson, FromJson, Repr

def medicare (e : Earners) := e.first.medicare + e.spouse.medicare

/-- Estimate Schedule 8812, line 21 by aggregating the covered amounts
    before rounding the reported line. Actual W-2 boxes 4 and 6 can differ. -/
private def employeeTax (first spouse wages : Int) : Int :=
  let social := min 176100 first + min 176100 spouse
  roundDollar (social * 620 + wages * 145) 10000

def estimatedFICA (e : Earners) : Int :=
  employeeTax e.first.oasdi e.spouse.oasdi (medicare e)

def forReturn (h : Household) : Option Earners → Int
  | some e => estimatedFICA e
  | none => employeeTax (A.headWages h) h.wagesSpouse h.wages

def extraMedicare (h : Household) (w : Option Earners) : Int :=
  let base := (w.map fun e => (medicare e : Int)).getD h.wages
  A.additionalMedicareCore h.filing base (A.seIncome10k h.seIncome)

theorem no_income_splitting (h : Household) (w : Earners) (amt : Int) :
    extraMedicare {h with wages := amt} (some w) = extraMedicare h (some w) := by rfl

/-- IRC §3102(f). Cumulative employer withholding in cents. The amount
    finally owed uses the employee's return-level filing threshold. -/
def cumulativeWithholding (medicareDollars : Nat) := (9*(medicareDollars-200000)+5)/10

theorem single_employer (n : Nat) (low : n ≤ 200000) :
    cumulativeWithholding n = 0 := by unfold cumulativeWithholding; omega

theorem withholding_not_liability :
    cumulativeWithholding 180000 = 0 ∧ A.additionalMedicareCore .mfs 180000 0 = 495 :=
  by decide +kernel

def validate (h : Household) (w : Option Earners) : Except String Unit := do
  if let some e := w then
    if (h.spouse.isNone && e.spouse != ⟨0,0⟩) ||
        [e.first,e.spouse].any (fun x => x.oasdi > 176100 || x.oasdi > x.medicare) ||
        (h.seIncome != 0 && min 176100 (A.headWages h) ≠ (e.first.oasdi : Int)) then
      throw "Review W-2 split, multiple employers, RRTA or differing Schedule SE wage base"

end TaxLaw.Wages
