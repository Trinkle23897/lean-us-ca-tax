import TaxLaw.AnnualFundingShortfall
namespace TaxLaw.RetirementLaw
open Lean
/-- §4971(c)(4)(B). Oldest debts first. The list includes the
    current contribution last, all in the same valuation units. -/
def allocateOld : List Nat → Nat → List Nat
 | [],_ => []
 | x::xs,p => (x-p)::allocateOld xs (p-x)

def allocation (p : List Nat × Nat) := allocateOld p.1 p.2

theorem every_old_prefix (a : List Nat) (paid i : Nat) :
    ((allocateOld a paid).take i).sum = (a.take i).sum-paid := by
  induction a generalizing paid i with
  | nil => simp [allocateOld]
  | cons y ys h =>
    cases i <;> simp [allocateOld,h]
    omega

theorem oldest_funded_first (x : List Nat × Nat) (v : List Nat) :
    some (allocation x)=some v ↔ v.length=x.1.length ∧
      ∀ i, (v.take i).sum = (x.1.take i).sum - x.2 := by
  have size (a : List Nat) (n : Nat) : (allocateOld a n).length=a.length := by
    induction a generalizing n <;> simp_all [allocateOld]
  have eq (a b : List Nat) (s : a.length=b.length) (terms : ∀ i, (a.take i).sum=(b.take i).sum) :
      a=b := by
    induction a generalizing b with
    | nil => cases b <;> simp_all
    | cons x xs h =>
      cases b with
      | nil => simp at s
      | cons y ys =>
        have value := terms 1
        simp at value
        have tail (i : Nat) := terms (i+1)
        simp [value] at tail
        simp [value,h ys (by simpa using s) tail]
  simp only [Option.some.injEq,allocation]
  constructor
  · rintro rfl;exact ⟨size ..,every_old_prefix _ _⟩
  · rintro ⟨s,t⟩;exact eq _ _ ((size ..).trans s.symm) (fun i => (every_old_prefix ..).trans (t i).symm)

/-- §§430(j)(4),433(f)(5). Adjusted disbursements and assets
    must be established for the relevant plan. Dollar inputs. -/
structure QuarterFunding where
  installmentsAndSizeCovered : Bool
  adjusted12 : Nat
  adjusted36 : Nat
  enrolledActuaryCertificationAccepted : Bool
  nonrecurringIn12 : Nat
  liquidAtClose : Nat
  deriving Repr, ToJson, FromJson

def exceptionalQuarter (x : QuarterFunding) :=
  x.enrolledActuaryCertificationAccepted && 3*x.adjusted12 > 2*x.adjusted36

def shortage (p : QuarterFunding) : Option Nat :=
  if !p.installmentsAndSizeCovered then some 0
  else if p.nonrecurringIn12 > p.adjusted12 then none
  else
    let costs := if exceptionalQuarter p then p.adjusted12-p.nonrecurringIn12 else p.adjusted12
    some (3*costs-p.liquidAtClose)

theorem two_or_three_times (x : QuarterFunding) (v : Nat) :
    shortage x = some v ↔ (¬x.installmentsAndSizeCovered ∧ v=0) ∨
      (x.installmentsAndSizeCovered ∧ x.nonrecurringIn12 ≤ x.adjusted12 ∧
       ((x.enrolledActuaryCertificationAccepted ∧ 2*x.adjusted36<3*x.adjusted12)
         → v=3*x.adjusted12 - (x.liquidAtClose + 3*x.nonrecurringIn12)) ∧
       ((¬x.enrolledActuaryCertificationAccepted ∨ 3*x.adjusted12 ≤ 2*x.adjusted36)
         → v=3*x.adjusted12-x.liquidAtClose)) := by
  simp [shortage,exceptionalQuarter];grind

/-- One assessment for the original quarter §4971(f)(1)-(3).
    The second charge concerns the *same* shortfall. Express both
    in cents before relief. Assess both only after the later four
    observations are established. -/
structure LiquidityHistory where
  quarter : QuarterFunding
  timelyInstallment : Bool
  amountPaidAgainstThisShortfall : Nat
  nextFourShortfalls : List Nat
  alreadyPaid100PercentForQuarter : Bool
  deriving Repr, ToJson, FromJson

def scheduledCharges (x : LiquidityHistory) (n : Nat) :=
  let base := if x.timelyInstallment then n-x.amountPaidAgainstThisShortfall else n
  (10*base,if x.nextFourShortfalls.all (· ≠ 0) then 100*base else 0)

def liquidityTaxes (x : LiquidityHistory) : Option (Nat × Nat) :=
  if x.alreadyPaid100PercentForQuarter then some (0,0)
  else if x.nextFourShortfalls.length ≠ 4 then none
  else (shortage x.quarter).map (scheduledCharges x)

def FiveQuarters (p : LiquidityHistory) (v : Nat × Nat) :=
  (p.alreadyPaid100PercentForQuarter ∧ v=(0,0)) ∨
  (¬p.alreadyPaid100PercentForQuarter ∧ p.nextFourShortfalls.length=4 ∧
     ∃ n, shortage p.quarter=some n ∧
       v.1+10*(if p.timelyInstallment then min n p.amountPaidAgainstThisShortfall else 0)=10*n ∧
       (0 ∈ p.nextFourShortfalls → v.2=0) ∧ (0 ∉ p.nextFourShortfalls → v.2=10*v.1))

theorem four_following_quarters (q : LiquidityHistory) (v : Nat × Nat) :
    liquidityTaxes q=some v ↔ FiveQuarters q v := by
  cases v
  cases r:shortage q.quarter <;> simp [liquidityTaxes,FiveQuarters,scheduledCharges,r] <;> grind

def shortageCase (extra : Nat) : QuarterFunding := ⟨true,200000+extra,300000,true,60000,400000⟩
def quarterHistory (last : Nat) : LiquidityHistory := ⟨shortageCase 1,true,10003,[100,200,50,last],false⟩
end TaxLaw.RetirementLaw
