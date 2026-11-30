import TaxLaw.MortgagePools
namespace TaxLaw.EntityIncomeLaw
open Lean
deriving instance Repr,ToJson,FromJson for Funds.Amendment

def retainedReference (x : Funds.Amendment) := x != .remainder
theorem local_loss_and_minimum_references (x : Funds.Amendment) (b : Bool) :
    some (retainedReference x) = some b ↔
     (b ↔ x = .conformingCAREScrossReference ∨ x = .inflationActAMTreference) := by
    cases x <;> cases b <;> decide +kernel

theorem regular_holder_ordinary (x : Funds.Regular) (v : Nat × Nat) :
    some (Funds.onSale x)=some v ↔
      v.1=x.accrued+min x.dispositionGain (x.yield110AFRSinceAcquisition-x.incomeActuallyIncludibleSinceAcquisition)
      ∧ v.1+v.2=x.accrued+x.dispositionGain := by
    cases v; simp [Funds.onSale,Funds.ordinaryAccrued,Funds.converted]; omega

def oneQuarter (p : Funds.Stake) :=
    if Funds.usableStake p then some (Funds.computeShare p) else none

theorem quarterly_basis_limited (x : Funds.Stake) (v : Funds.Residual) :
    oneQuarter x=some v ↔ Funds.usableStake x ∧
    v.allocated=Funds.allocation x ∧
    let before := x.openingBasis+v.allocated.toNat
    v.distributionGain=x.closingDistribution-before ∧
    v.allowedLoss=min (-v.allocated).toNat (before-x.closingDistribution) ∧
    v.allowedLoss+v.carriedLoss=(-v.allocated).toNat ∧
    v.endingBasis+v.allowedLoss+x.closingDistribution=before+v.distributionGain ∧
    v.excessInclusion=v.allocated.toNat-(if x.disregardAccruals then 0 else x.statutoryDailyAccrualsHeld) := by
    cases v; simp [oneQuarter,Funds.computeShare]; grind

structure ExcessIncome where
    totalOfExcessInclusions : Nat
    incomeBeforeFloor : Nat
    amtiBeforeFloor : Nat
    subjectTo511 : Bool
    deriving Repr,ToJson,FromJson

/-- Use a single amount for a group filing a consolidated
    return. Return taxable income, AMTI and the UBTI item. -/
def residualFloor (x : ExcessIncome) :=
   let excess := x.totalOfExcessInclusions
   (Funds.floorInclusions x.incomeBeforeFloor excess,Funds.floorInclusions x.amtiBeforeFloor excess,
       if x.subjectTo511 then excess else 0)

theorem excess_floors (x : ExcessIncome) (v : Nat × Nat × Nat) :
   some (residualFloor x)=some v ↔
    let income := x.totalOfExcessInclusions
    income ≤ v.1 ∧ income ≤ v.2.1 ∧ v.1-income=x.incomeBeforeFloor-income ∧
     v.2.1-income=x.amtiBeforeFloor-income ∧
    ((x.subjectTo511 ∧ v.2.2=income) ∨ (¬x.subjectTo511 ∧ v.2.2=0)) := by
    rcases v with ⟨_,_,_⟩
    cases h : x.subjectTo511 <;> simp [residualFloor,Funds.floorInclusions,h] <;> omega
end TaxLaw.EntityIncomeLaw
