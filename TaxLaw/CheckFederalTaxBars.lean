import TaxLaw.StatutoryCheck
import TaxLaw.TaxDeduction

namespace TaxLaw.CheckFederalTaxBars
open Lean StatutoryCheck

/-- §275 tests the levy itself. A nil bar leaves positive authority
    for deduction to the relevant provision, particularly §164. -/
inductive Levy where
  | federalIncome | ficaEmployee3101 | railEmployee3201 | railRepresentative3211 | wageWithholding3402
  | federalWarOrExcessProfits | estateInheritanceLegacySuccessionGift
  | foreignOrPossessionIncomeWarOrExcessProfits (electedAny901 : Bool)
  | realProperty (shareImposedOnOthersCents : Nat)
  | otherExciseChapter (number : String)
  | selfEmployment1401 (additionalMedicareCents : Nat)
  | other
  deriving Repr, ToJson, FromJson

structure Tax where
  levy : Levy
  assessedCents : Nat
  deriving Repr, ToJson, FromJson

def deniedHalfCents (x : Tax) : Nat :=
  let n := 2*x.assessedCents
  match x.levy with
  | .realProperty other => SALT.denied (2*other) .realAllocatedToOther
  | .selfEmployment1401 extra =>
    SALT.denied n (.federalIncomeIncludingPayroll (x.assessedCents - extra))
  | .foreignOrPossessionIncomeWarOrExcessProfits any => SALT.denied n (.foreignOrPossessionIncome any)
  | .otherExciseChapter k => SALT.denied n (.chapter k)
  | .estateInheritanceLegacySuccessionGift => SALT.denied n .transferTaxes
  | .federalWarOrExcessProfits => SALT.denied n .federalProfits
  | .other => 0
  | _ => SALT.denied n (.federalIncomeIncludingPayroll 0)

def valid (x : Tax) :=
  match x.levy with
  | .realProperty m | .selfEmployment1401 m => decide (m ≤ x.assessedCents)
  | _ => true

def splitNeeded := "Separate the other owner's tax or additional Medicare tax within the amount assessed"

structure Barred where
  disallowedHalfCents : Nat
  deriving DecidableEq, Repr, ToJson

def run (x : Tax) : Outcome Barred :=
  if valid x then
    let barred := deniedHalfCents x
    if barred = 0 then .outside
    else if barred = 2*x.assessedCents then .ordinary ⟨barred⟩ else .special ⟨barred⟩
  else .needs splitNeeded

def statutoryBar (x : Tax) : Nat :=
  let n := x.assessedCents
  match x.levy with
  | .federalIncome | .ficaEmployee3101 | .railEmployee3201 | .railRepresentative3211
  | .wageWithholding3402 | .federalWarOrExcessProfits | .estateInheritanceLegacySuccessionGift
  | .foreignOrPossessionIncomeWarOrExcessProfits true => n+n
  | .otherExciseChapter k => if k = "37" ∨ k = "41" ∨ k = "42" ∨ k = "43" ∨ k = "44" ∨
      k = "45" ∨ k = "46" ∨ k = "50A" ∨ k = "54" then n+n else 0
  | .selfEmployment1401 additional => n + additional
  | .realProperty allocated => allocated+allocated
  | .foreignOrPossessionIncomeWarOrExcessProfits false | .other => 0

theorem amount_exact (x : Tax) (h : valid x = true) :
    deniedHalfCents x = statutoryBar x ∧ statutoryBar x ≤ 2*x.assessedCents := by
  rcases x with ⟨k,n⟩
  cases k with
  | otherExciseChapter str =>
    simp only [statutoryBar,deniedHalfCents,SALT.denied,List.contains_iff_mem,List.mem_cons,
      List.not_mem_nil,or_false]
    split <;> omega
  | foreignOrPossessionIncomeWarOrExcessProfits b =>
    cases b <;> simp [statutoryBar,deniedHalfCents,SALT.denied] <;> omega
  | _ => simp_all [statutoryBar,deniedHalfCents,SALT.denied,valid] <;> omega

def law (x : Tax) (y : Outcome Barred) : Prop :=
  let b := statutoryBar x
  (valid x = false ∧ y = .needs splitNeeded) ∨
  (valid x = true ∧
    ((b = 0 ∧ y = .outside) ∨
     (0 < b ∧ b = 2*x.assessedCents ∧ y = .ordinary ⟨b⟩) ∨
     (0 < b ∧ b < 2*x.assessedCents ∧ y = .special ⟨b⟩)))

theorem agrees (x : Tax) (y : Outcome Barred) : run x = y ↔ law x y := by
  cases h : valid x with
  | false => simp [run,law,h,eq_comm]
  | true =>
    have hr := amount_exact x h
    simp only [run,law,h,↓reduceIte,hr.1]
    grind

theorem payroll_is_distinct :
    run ⟨.selfEmployment1401 121,50120⟩ = .special ⟨50241⟩ ∧
    run ⟨.wageWithholding3402,50120⟩ = .ordinary ⟨100240⟩ ∧
    run ⟨.foreignOrPossessionIncomeWarOrExcessProfits false,50120⟩ = .outside ∧
    run ⟨.otherExciseChapter "50A",50120⟩ = .ordinary ⟨100240⟩ := by decide +kernel

def taxBars : Rule := rule law run agrees ⟨.selfEmployment1401 121,50120⟩

end TaxLaw.CheckFederalTaxBars
