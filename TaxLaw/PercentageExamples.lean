import TaxLaw.PrintedQuery
import TaxLaw.PercentageLinked
namespace TaxLaw.Quoted
open Lean
def smallS (mixed : Bool) : Query :=
  ⟨.percentage ⟨.caml 1 1 2,""⟩,some true,Portion.observed (if mixed then 3 else 11) 200 100000⟩

def previousMinimum (old : Bool) : Query :=
  ⟨.percentage ⟨if old then .digits 7 0 else .digits 665 2,""⟩,some true,
    Portion.observed 665 10000 100000⟩

def priceChange (rise : Nat) : Query :=
  ⟨.percentage ⟨.digits 2 0,"exceed"⟩,some true,
    Portion.observed 2 100 100000 (some rise)⟩

def discountThreshold (basis : Nat) : Query :=
  ⟨.percentage ⟨.printed 0 .quarter true,""⟩,some true,Portion.observed 25 10000 basis⟩

theorem consequential_typography :
    (evaluate (smallS true)).reading = Portion.component 3 200 100000 ∧
    (evaluate (smallS false)).reading = .review ∧
    (evaluate (previousMinimum true)).reading = .review ∧
    (evaluate (previousMinimum false)).reading = Portion.component 665 10000 100000 := by
  decide +kernel
end TaxLaw.Quoted
