import TaxLaw.PlanNotices
namespace TaxLaw.HealthPlans
open SourceReading Procedure Merchants Lean
/-- Worksheet N and Worksheet Q, Pub. 974. One arrangement, constant
    self and actual monthly benefit during coverage, integral-dollar inputs.
    The employee's own tax household is the only impacted coverage family. -/
structure Allowance where
  family : Bool
  selfAmountPerMonth : Nat
  actualAmountPerMonth : Nat
  employerNotLargeAndNoGroupPlan : Bool
  employerOnlyNoSalaryReduction : Bool
  coverageProofForMedicalPayments : Bool
  sameOrPermittedSinglePolicyVariationForAllEligible : Bool
  deriving Repr, ToJson, FromJson
def fits (a : Allowance) := a.employerNotLargeAndNoGroupPlan && a.employerOnlyNoSalaryReduction &&
  a.coverageProofForMedicalPayments && a.sameOrPermittedSinglePolicyVariationForAllEligible &&
  a.selfAmountPerMonth*12≤6350 && a.actualAmountPerMonth*12 ≤ (if a.family then 12800 else 6350) &&
  (a.family || a.actualAmountPerMonth==a.selfAmountPerMonth)
def affordable (a : Allowance) (household selfSilver : Nat) : Bool :=
  120000*(selfSilver-a.selfAmountPerMonth) ≤ 902*household
def monthResult (a : Allowance) (household : Nat) (selfSilver : Option Nat) (pre : Nat) :=
  match selfSilver with
  | none => pre
  | some amount => if affordable a household amount then 0 else pre-a.actualAmountPerMonth
theorem does_not_increase (a : Allowance) (i : Nat) (q : Option Nat) (x : Nat) :
 monthResult a i q x ≤ x := by cases q <;> simp [monthResult]; split <;> omega
theorem coverage_month_excluded (a : Allowance) (i b v : Nat) (h : affordable a i b) :
 monthResult a i (some b) v=0 := by simp [monthResult,h]
def adjust (a : Allowance) (months : List (Option Nat)) (m : Marketplace.Monthly) :=
  {m with allowedEach := List.zipWith (monthResult a m.householdIncome) months m.allowedEach}
def method (a : Allowance) (months : List (Option Nat)) (q : Marketplace.Policy) : Personal.PremiumMethod :=
 fun x h magi ss =>
   Marketplace.useCredits h.filing (adjust a months (Marketplace.worksheet q h x.base.california.spouseDependent magi ss))
theorem no_state_adjustment (x : Personal.Input) (p : Personal.Prepared) (a : Allowance)
   (months : List (Option Nat)) (q : Marketplace.Policy) (i j : Bool) :
    (Personal.finish x p (Personal.federalWith (method a months q) x p i)).california =
     (Personal.finish x p (Personal.federalWith (Marketplace.reconcile q) x p j)).california := rfl
structure CoveredInput where
  beforeReimbursement : Marketplace.Bundle
  arrangement : Allowance
  selfSilverIfQSEHRA : List (Option Nat)
  ffActualPermittedBenefit : Nat
  essentialCoverageAllCareMonthsAndOnlyTheseSingleEmployerHouseholdEffectsChecked : Bool
  deriving Repr,ToJson,FromJson
structure CoveredOutput where
  householdIncome : Nat
  affordableEach : List (Option Bool)
  ordinaryAllowedBeforeQSEHRA : Nat
  actualAllowedEach : List Nat
  actualAnnualAllowed : Nat
  repayment : Int
  federalNetTax : Int
  stateNetTax : Int
  combinedNetTax : Int
  deriving Repr,ToJson,DecidableEq
def calculateBenefit (x : CoveredInput) : Except String CoveredOutput := do
 let a := x.arrangement
 let ms := x.selfSilverIfQSEHRA
 if !x.essentialCoverageAllCareMonthsAndOnlyTheseSingleEmployerHouseholdEffectsChecked ||
    !fits a || ms.length != 12 || (ms.filterMap id).isEmpty || ms.contains (some 0) ||
    (ms.filterMap id).length*a.actualAmountPerMonth != x.ffActualPermittedBenefit then
    throw "Verify 2025 arrangement, all affected months, shared benefit, essential coverage, proof and W-2 code FF."
 let q := x.beforeReimbursement
 let ref ← Marketplace.insured q
 let lines := adjust a ms ref.lines
 let y ← Personal.calculateWith (method a ms q.policy) q.person
 if y.federal.line.ptc != lines.allowedEach.sum || y.california.netTax != ref.taxes.california.netTax then
    throw "Monthly credit reconciliation or independent state calculation failed."
 return ⟨lines.householdIncome,ms.map (fun b => b.map (affordable a lines.householdIncome)),
   ref.lines.allowedEach.sum,lines.allowedEach,lines.allowedEach.sum,y.federal.audit.health.repayment,
   y.federal.line.netTax,y.california.netTax,y.netTax⟩
def qualifiesAt (benefit m : Nat) : CoveredInput :=
 let person := Marketplace.benchmark 60000
 let policy := {person.policy with months:=List.replicate 12 (Marketplace.Premium.mk 705 651 true 0)}
 let a : Allowance := ⟨false,benefit,benefit,true,true,true,true⟩
 ⟨{person with policy},a,List.replicate (12-m) none ++ List.replicate m (some 651),m*benefit,true⟩
end TaxLaw.HealthPlans
