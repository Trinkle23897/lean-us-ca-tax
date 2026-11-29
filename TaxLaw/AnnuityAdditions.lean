import TaxLaw.AnnuityBasis
namespace TaxLaw.ReceiptsLaw
open Lean
-- Additional tax on a single taxable portion, in 1/1000 dollar.
-- No stacking the §72(q) addition on a plan subject to (t), even
-- where (t)(2) itself grants relief.
structure EarlyContract where
 mec7702AInsteadOfAnnuity : Bool
 taxable : Nat
 older59Half : Bool
 disabled72m7 : Bool
 equalLifePaymentsAtLeastAnnually : Bool
 afterDeathOfHolderOrPrimaryAnnuitant : Bool
 paymentsOverLifeSatisfying401a9 : Bool
 listedE5D : Bool
 preAugust141982Investment : Bool
 fundingAsset130dIgnoringAssignment : Bool
 governedByT : Bool
 immediateU4 : Bool
 employerPlanTerminationHeldUntilSeparation : Bool
 deriving Repr,ToJson,FromJson
def exemptContract (x : EarlyContract) :=
 x.older59Half || x.disabled72m7 || x.equalLifePaymentsAtLeastAnnually ||
   (!x.mec7702AInsteadOfAnnuity && (x.afterDeathOfHolderOrPrimaryAnnuitant ||
      x.paymentsOverLifeSatisfying401a9 || x.listedE5D || x.preAugust141982Investment ||
      x.fundingAsset130dIgnoringAssignment || x.governedByT || x.immediateU4 ||
      x.employerPlanTerminationHeldUntilSeparation))
def addition72 (ca : Bool) (x : EarlyContract) :=
 if exemptContract x then 0 else (if ca then 25 else 100)*x.taxable
def Penalized (x : EarlyContract) : Prop :=
 ¬x.older59Half ∧ ¬x.disabled72m7 ∧ ¬x.equalLifePaymentsAtLeastAnnually ∧
 (x.mec7702AInsteadOfAnnuity ∨ (¬x.afterDeathOfHolderOrPrimaryAnnuitant ∧
  ¬x.paymentsOverLifeSatisfying401a9 ∧ ¬x.listedE5D ∧ ¬x.preAugust141982Investment ∧
  ¬x.fundingAsset130dIgnoringAssignment ∧ ¬x.governedByT ∧ ¬x.immediateU4 ∧
  ¬x.employerPlanTerminationHeldUntilSeparation))
theorem exclusive_contract (ca : Bool) (x : EarlyContract) (v : Nat) :
 some (addition72 ca x) = some v ↔ (¬Penalized x → v=0) ∧
  (Penalized x → v=(if ca then 25 else 100)*x.taxable) := by
 have p : exemptContract x = false ↔ Penalized x := by simp [exemptContract,Penalized];grind
 simp [addition72];grind
-- §72(m)(5) has a different five-plan-year owner test. Owner
-- or successor, portion exceeding the benefits under the formula.
structure ExtraBenefit where
 trust401aOrPlan403a : Bool
 planYearsFromLatestOwner416InPrecedingYears : Option Nat
 regulatedTaxableExcessToOwnerOrSuccessor : Nat
 deriving Repr,ToJson,FromJson
def ownerTax (ca : Bool) (x : ExtraBenefit) :=
 let y := x.planYearsFromLatestOwner416InPrecedingYears.getD 6
 if x.trust401aOrPlan403a && 1 ≤ y && y ≤ 5 then
   (if ca then 25 else 100)*x.regulatedTaxableExcessToOwnerOrSuccessor else 0
theorem excess_formula (ca : Bool) (x : ExtraBenefit) (n : Nat) :
 some (ownerTax ca x) = some n ↔
 (if x.trust401aOrPlan403a ∧ x.planYearsFromLatestOwner416InPrecedingYears.getD 0 ∈ [1,2,3,4,5]
  then n=(if ca then 25 else 100)*x.regulatedTaxableExcessToOwnerOrSuccessor else n=0) := by
 cases h : x.planYearsFromLatestOwner416InPrecedingYears <;> simp [ownerTax,h] <;> grind
structure StateNotice where
  payment : California.Date
  qualifiedRetirementPlan : Bool
  notice18670 : Bool
  notice18670_5 : Bool
  distributedBecauseOfNotice : Bool
  deriving Repr,ToJson,FromJson
def waived (x : StateNotice) :=
 if x.payment.valid then some (x.payment.year ≥ 2000 && x.qualifiedRetirementPlan &&
        x.distributedBecauseOfNotice && (x.notice18670 || x.notice18670_5)) else none
theorem notice_exception_CA (x : StateNotice) (v : Bool) :
 waived x = some v ↔ x.payment.valid ∧
 (v = true ↔ x.payment.year>1999 ∧ (x.notice18670 ∨ x.notice18670_5) ∧
    x.qualifiedRetirementPlan ∧ x.distributedBecauseOfNotice) := by
 simp [waived];grind
def endowment (mec : Bool) : EarlyContract :=
 ⟨mec,8400,false,false,false,true,false,false,false,false,false,false,false⟩
def noticeOn (year : Nat) : StateNotice := ⟨⟨year,1,1⟩,true,false,true,true⟩
end TaxLaw.ReceiptsLaw
