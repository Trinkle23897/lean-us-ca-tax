import California.Examples

/-! 2025 Form 540 lines 13, 17, 31 and 32. Federal AGI can change
    California's exemption credit despite equal California taxable income.
    Two separately assumed sets of eligibility facts, not an election. -/
namespace California.StockCredit
open Lean

/-- Same taxpayer with a long-term stock gain that cannot be excluded. -/
def ordinary : Case :=
  { Examples.owner with household := {Examples.worker with longTermGains := 1000000} }

structure Comparison where
  federalAGI : Int
  californiaAGI : Int
  californiaTaxable : Int
  californiaBeforeCredits : Int
  californiaExemption : Int
  californiaHealthTax : Int
  federalNet : Int
  californiaNet : Int
  combined : Int
  deriving DecidableEq, ToJson

def summary (x : Combined) : Comparison :=
  let s := x.california
  ⟨x.federal.agi, s.worldAGI, s.source.taxable, s.source.regular,
    s.exemptionCredit, s.behavioralHealthTax, x.federal.netTax, s.netTax, x.netTax⟩

def both : Option (Comparison × Comparison) := do
  let taxable ← (calculate ordinary).toOption
  let excluded ← (Equity.sell Examples.owner Examples.stock).toOption
  some (summary taxable, summary excluded.result)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem same_state_base :
    both = some
      (⟨1100000,1100000,1094294,115435,  0,943,237743,116378,354121⟩,
       ⟨ 100000,1100000,1094294,115435,153,943, 13455,116225,129680⟩) :=
  by decide +kernel

/-- Single, age 35, no other exemptions. This is the amount *available*
    at line 32, before applying the credit against positive state tax. -/
theorem exemption_limits (agi : Int) :
    (exemption Examples.worker false agi = 153 ↔ agi ≤ 252203) ∧
    (exemption Examples.worker false agi = 0 ↔ 314704 ≤ agi) := by
  simp [exemption, personUnits, threshold, Examples.worker, pos]
  omega

end California.StockCredit

#print axioms California.StockCredit.same_state_base
#print axioms California.StockCredit.exemption_limits
