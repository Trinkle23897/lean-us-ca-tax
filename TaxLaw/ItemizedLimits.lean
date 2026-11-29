import TaxLaw.ExpenseClassification
import TaxLaw.ListedChild
namespace TaxLaw.OrdinaryBase
open Lean
open Definitions California Lists
theorem restored_claim (n : Nat) :
    miscellaneous true 2025 .caClaim17049 n = false ↔ 3000 < n := by
  simp [miscellaneous]

-- For the isolated category. The references to the §162(a) dollar
-- limitation predate the zero deduction for Congressional living
-- expenses in the current §162(a), second sentence.
def limitedFloor (ca : Bool) (agi : Int) (expense cap162a : Nat) :=
  min cap162a (itemFloor ca 2025 agi [(.other,expense)]).1
theorem floor_before_cap (agi : Int) (n cap : Nat) :
    limitedFloor true agi n cap = min cap (n-(percent (pos agi) 2).toNat) ∧
    limitedFloor false agi n cap = 0 ∧ limitedFloor true agi n 0 = 0 := by
  simp [limitedFloor,itemFloor,miscellaneous,pos,Int.max_comm]

def adjustedHighest (x : Overall) :=
   (x.taxableBeforeSection + x.itemizedAfterOtherLimits - x.bracket37Starts).toNat
theorem after_other_limits (x : Overall) :
    Lists.read (.quantity .lesser) [1,2]
      (Lists.pair 1 2 x.itemizedAfterOtherLimits (adjustedHighest x)) =
    .resolved (.amount ⟨(laterReduction37ths x / 2 : Nat),1⟩) ∧
    laterReduction37ths x ≤ 2*x.itemizedAfterOtherLimits := by
  simp [Lists.read,amount,select,Lists.pair,laterReduction37ths,adjustedHighest,
    Values.positions,Operator.arityOk]
  omega

theorem state_keeps_protected (x : StateLimit)
    (v : x.protectedBySpecifiedFederal68c ≤ x.itemizedAfterOtherLimits) :
    0 ≤ reduction x ∧ x.protectedBySpecifiedFederal68c ≤ x.itemizedAfterOtherLimits-reduction x ∧
    (x.federalAGI ≤ threshold x.filing → reduction x = 0) := by
  unfold reduction limitation percent nearest pos; omega

-- On Schedule P the itemized deduction limitation is reversed
-- but miscellaneous deductions themselves are disallowed.
theorem amt_reversal (h : TaxCode.Individual.Household) (a : ItemInputs) (n : Nat) (agi : Int) :
    (itemized h {a with miscSubjectToFloor := n} agi).forAMT = (itemized h a agi).forAMT := by
  simp only [itemized]; omega
end TaxLaw.OrdinaryBase
