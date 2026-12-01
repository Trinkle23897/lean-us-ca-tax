import TaxLaw.CheckCorporateFacts
import TaxLaw.SalesRates

namespace TaxLaw.CheckCorporate
open StatutoryCheck
open California (Date)

/-- The date concerns the identified *version* of a statute. A superseded
    version of the same section can still govern the 2025 transaction. -/
inductive RetailPeriod where
  | bondRecovery | bridgeTax | digitalRevision | badDebtRevision

def RetailPeriod.includes (p : RetailPeriod) (date : Nat) : Prop :=
  match p with
  | .bondRecovery => 20040701 ≤ date ∧ date < 20160101
  | .bridgeTax => 20090401 ≤ date ∧ (date < 20110701 ∨ date < 20120701)
  | .digitalRevision => 20270101 ≤ date
  | .badDebtRevision => 20280101 ≤ date

def salesYear (d : Date) := d.valid && 20250101 ≤ d.stamp && d.stamp < 20260101
def salesYearGap := "A valid calendar date for the 2025 event"

theorem disjoint_windows (p : RetailPeriod) (d : Date) (h : salesYear d) :
    ¬p.includes d.stamp := by
  simp only [salesYear,Bool.and_eq_true,decide_eq_true_eq] at h
  cases p <;> unfold RetailPeriod.includes <;> omega

def unavailableRetailVersion (d : Date) : Outcome Unit :=
  requireFacts (salesYear d) salesYearGap .outside

def LawRetailWindow (s : RetailPeriod) (d : Date) (y : Outcome Unit) :=
  Supported (d.valid ∧ 20250101 ≤ d.stamp ∧ d.stamp < 20260101)
    salesYearGap (¬s.includes d.stamp ∧ y = .outside) y

theorem closed_period (s : RetailPeriod) (d : Date) (y : Outcome Unit) :
    unavailableRetailVersion d = y ↔ LawRetailWindow s d y := by
  have inYear : salesYear d ↔ d.valid ∧ 20250101 ≤ d.stamp ∧ d.stamp < 20260101 := by
    simp [salesYear,and_assoc]
  have closed := disjoint_windows s d
  unfold unavailableRetailVersion LawRetailWindow requireFacts Supported
  rw [←inYear]
  grind

def closedRetailRule (s : RetailPeriod) : Rule :=
  rule (LawRetailWindow s) unavailableRetailVersion (closed_period s) ⟨2025,12,31⟩

end TaxLaw.CheckCorporate
