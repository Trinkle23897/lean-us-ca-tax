import TaxLaw.CollegeBasis
import TaxLaw.CompensationReturn

namespace TaxLaw.Savings
open Lean

inductive Benefit where
  | tuition (x : Facts) (cost : Expenses)
  | able (x : ABLE)
  deriving Repr, FromJson, ToJson

def compute (ca : Bool) : Benefit → Except String Charge
  | .tuition x y => do
    let t := Transfer.education x y
    if !valid t then throw "Review 2025 education costs, limits, benefits and 1099-Q"
    return college ca t
  | .able x => do
    if !admissible x then throw "Review 2025 ABLE eligibility, disability expenses and 1099-QA"
    return disability ca x

structure Return where
  person : Personal.Input
  distribution : Benefit
  allocationsClocksCreditsBenefitsAndNoOtherEffectsConfirmed : Bool
  deriving Repr, FromJson, ToJson

structure Result where
  federal : Charge
  california : Charge
  owner : Personal.Output
  deriving Repr, ToJson

def withdrawal (x : Return) : Except String Result := do
  let r := x.person
  let h := r.base.household
  let s := r.base.california
  if !x.allocationsClocksCreditsBenefitsAndNoOtherEffectsConfirmed || h.head.age < 24 ||
      r.child.isSome || Personal.has2555 r || h.otherIncome != 0 ||
      r.pension?.isSome || h.studentLoanInterest != 0 || !h.qualifiedTuition.isEmpty ||
      r.credits.lifeLearningExpenses != 0 || s.residence.source?.isSome || s.otherTax63 != 0 ||
      s.adjustments.otherSubtractions + s.adjustments.otherAdditions != 0 then
    throw "One full-year adult resident recipient. Verify net expenses across all grants, plans, credits and exceptions"
  let us ← compute false x.distribution
  let ca ← compute true x.distribution
  let base := {r.base with
    household := {h with otherIncome := us.taxableEarnings},
    california := {s with
      adjustments := Personal.supportAdjustment s.adjustments ((ca.taxableEarnings:Int)-us.taxableEarnings),
      otherTax63 := ca.additionalTax}}
  let y ← Personal.calculate {r with base}
  if y.federal.line.agi > 125000 then throw "Review NIIT treatment and MAGI"
  return ⟨us,ca,Remuneration.schedule2 y us.additionalTax⟩

def course (day : Nat) : Return :=
  ⟨Cases.baseline,.tuition ⟨⟨2025,7,day⟩,10000,3200,.none,0,0⟩ {k12OtherNew := 10000},true⟩

def living (expenses : Nat) : Return :=
  ⟨Cases.baseline,.able ⟨true,25,2025,true,expenses,⟨⟨2025,3,3⟩,5000,2000,.none,0,0⟩⟩,true⟩

/-- The first two §529 examples use the expenses *after* tax-free
    assistance and (in the second case) allocation to an AOTC. -/
theorem irs_earned_share :
    let x : Facts := ⟨⟨2025,8,1⟩,5300,950,.none,0,0⟩
    (charge false x (8300-3100)).taxableEarnings = 18 ∧
    (charge false x (8300-3100-4000)).taxableEarnings = 735 := by decide +kernel

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
theorem separate_dates :
    let f := fun d => (withdrawal (course d)).toOption.map
      (fun y => (y.owner.federal.line.agi,y.owner.california.worldAGI,y.owner.california.otherTaxes))
    f 4 = some (103200,103200,80) ∧ f 5 = some (100000,103200,80) := by decide +kernel

end TaxLaw.Savings
