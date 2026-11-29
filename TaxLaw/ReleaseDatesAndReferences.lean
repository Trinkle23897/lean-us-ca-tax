import TaxLaw.RemainingPayments
namespace TaxLaw.ReplacementLaw
open Lean
def edition1062 (p : California.Date) :=
 if p.valid2025 then some (if 20250704<p.stamp then (1063,true) else (1062,false)) else none
theorem for_this_tax_year (p : California.Date) (v : Nat × Bool) :
 edition1062 p=some v ↔ p.valid2025 ∧
   ((v.1=1062 ∧ ¬v.2 ∧ p.stamp≤20250704) ∨ (v.1=1063 ∧ v.2 ∧ 20250704<p.stamp)) := by
 cases v;simp [edition1062];grind
structure ResearchCost where
 deductionCited : String
 timingAndAdoptionVerified : Bool
 benefited : Nat
 allowableCurrentAndEarlier : Nat
 deriving ToJson,FromJson,Repr
def permittedExpense (older : Bool) (p : ResearchCost) :=
 let t := if older then ["174(b)(1)"] else ["174","174A(c)"]
 if t.contains p.deductionCited && p.timingAndAdoptionVerified then
     oneDelta (.mine616Research174or174Ac p.benefited p.allowableCurrentAndEarlier) else none
theorem earlier_research_only (older : Bool) (p : ResearchCost) (v : Int) :
 permittedExpense older p=some v ↔ p.timingAndAdoptionVerified ∧
  ((older ∧ p.deductionCited="174(b)(1)") ∨ (¬older ∧ (p.deductionCited="174" ∨ p.deductionCited="174A(c)"))) ∧
  -v=max (p.benefited:Int) p.allowableCurrentAndEarlier := by
 cases older <;>simp [permittedExpense,oneDelta,Disposition.change,ordinaryChange] <;>grind
def sameMineral (u : Bool) := if u then some 614 else none
theorem mineral_treatment (q : Bool) (v : Nat) :
 sameMineral q=some v ↔ q ∧ v=614 := by cases q <;>simp [sameMineral,eq_comm]
def repeal (u : Nat) := [10,12,13,24,25,27].contains u
theorem paragraphs_with_no_rule (q : Nat) (v : Bool) :
 some (repeal q)=some v ↔ (v=true ↔ q=10 ∨ q=12 ∨ q=13 ∨ q=24 ∨ q=25 ∨ q=27) := by
 rw [yes_no];simp [repeal]
end TaxLaw.ReplacementLaw
