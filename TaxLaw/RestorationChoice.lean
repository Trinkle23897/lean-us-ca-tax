import TaxLaw.RestorationYears
namespace TaxLaw.Assess
open Lean
-- All tax and charge amounts below are nonnegative whole dollars.
-- Subtractions used for the comparison itself take place in ℤ.
inductive OtherPurposes where | unrestrictedHere | federalSubtitleA | stateParts10and10point2
  deriving DecidableEq,Repr,ToJson
structure Balance where
  choseCredit : Bool
  deductionDisallowedElsewhere : OtherPurposes
  taxThisYear : Nat
  deemedPaymentOnFinalPaymentDay : Nat
  carrybackOverpaymentOtherYears : Nat
  deriving DecidableEq,Repr,ToJson
def net (y : Balance) : Int := (y.taxThisYear : Int) -
   y.deemedPaymentOnFinalPaymentDay-y.carrybackOverpaymentOtherYears
def disallow (s : Bool) : OtherPurposes := if s then .stateParts10and10point2 else .federalSubtitleA
def compareClaims (s : Bool) (deduct ordinary prior carryback : Nat) : Balance :=
  if (ordinary:Int)-prior < (deduct:Int)-carryback then
      ⟨true,disallow s,ordinary-prior,prior-ordinary,0⟩
  else ⟨false,.unrestrictedHere,deduct,0,carryback⟩
def Cheaper (s : Bool) (deduct ordinary prior carryback : Nat) (y : Balance) :=
    (y.choseCredit ↔ (ordinary:Int)-prior < (deduct:Int)-carryback) ∧
    net y = min ((deduct:Int)-carryback) ((ordinary:Int)-prior) ∧
    (y.taxThisYear = 0 ∨ y.deemedPaymentOnFinalPaymentDay = 0) ∧
    y.carrybackOverpaymentOtherYears = (if y.choseCredit then 0 else carryback) ∧
    y.deductionDisallowedElsewhere = (if y.choseCredit then disallow s else .unrestrictedHere)
theorem all_components (s : Bool) (d o a b : Nat) (y : Balance) :
    compareClaims s d o a b = y ↔ Cheaper s d o a b y := by
  unfold Cheaper compareClaims net
  cases y with
  | mk c ban t e k =>
    by_cases lo : (o:Int)-a < (d:Int)-b <;> cases c <;> simp [lo] <;> grind
theorem matches_old_comparison (s : Bool) (p : Definitions.Restoration) :
    let n := compareClaims s p.withDeduction p.withoutDeduction p.priorDecrease 0
    let m := Definitions.relief s p
    n.choseCredit = m.usePriorReductionAndDisallowOtherDeduction ∧
    n.deemedPaymentOnFinalPaymentDay = m.deemedPaidOnLastPaymentDay ∧ n.taxThisYear = m.current := by
  unfold compareClaims Definitions.relief
  dsimp only;split <;> simp <;> omega
theorem tied_deduction (s : Bool) (d o a b : Nat) (same : d+a=o+b) :
    (compareClaims s d o a b).choseCredit = false := by
  simp [compareClaims,show ¬ (o:Int)-a < (d:Int)-b by omega]
end TaxLaw.Assess
