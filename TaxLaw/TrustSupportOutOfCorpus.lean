import TaxLaw.ControlAndBorrowing
namespace TaxLaw.FiduciaryLaw
open Lean
/-- §677(b) for an obligated grantor (beneficiary other than
    spouse) and §678(c) for an obligated trustee. The sole power
    is discretionary support. Payments from prior income or corpus
    are second-tier distributions before applying §662 limits. -/
structure Maintenance where
  onlySupportPower : Bool
  holderLegallyObligated : Bool
  heldAsTrusteeOrCotrustee : Bool
  anotherMayDecide : Bool
  beneficiaryIsGrantorSpouse : Bool
  currentIncomeUsed : Nat
  priorOrPrincipalUsed : Nat
  deriving Repr, ToJson, FromJson

def supportPowerOnly (grantor : Bool) (p : Maintenance) :=
  p.onlySupportPower && p.holderLegallyObligated &&
    (if grantor then !p.beneficiaryIsGrantorSpouse && (p.heldAsTrusteeOrCotrustee || p.anotherMayDecide)
                else p.heldAsTrusteeOrCotrustee)

def supportPortion (grantor : Bool) (p : Maintenance) : Option (Nat × Nat) :=
  if supportPowerOnly grantor p then some (p.currentIncomeUsed,p.priorOrPrincipalUsed) else none

theorem actual_payment_and_second_tier (grantor : Bool) (p : Maintenance) (v : Nat × Nat) :
    supportPortion grantor p=some v ↔ p.onlySupportPower ∧ p.holderLegallyObligated ∧
       (grantor → ¬p.beneficiaryIsGrantorSpouse ∧ (p.heldAsTrusteeOrCotrustee ∨ p.anotherMayDecide)) ∧
       (¬grantor → p.heldAsTrusteeOrCotrustee) ∧
       v.1=p.currentIncomeUsed ∧ v.2=p.priorOrPrincipalUsed := by
  cases v; cases grantor <;> simp [supportPortion,supportPowerOnly] <;> grind

structure Vesting where
  soleVestingPowerNow : Bool
  modificationRetainedOwnershipControl : Bool
  powerOverIncome : Bool
  grantorOr679TransferorOtherwiseOwner : Bool
  disclaimedWithinReasonableTimeAfterNotice : Bool
  supportOnlyAsTrustee : Bool
  actualCurrentSupport : Nat
  attributableAmount : Nat
  deriving Repr, FromJson, ToJson

/-- One portion with the income or corpus power classified. Excludes
    the separate QSST route. Existing ownership overrides an income
    power under §678(b); the statutory exception is not about a
    power over corpus merely by virtue of owning income. -/
def HolderEntitled (x : Vesting) :=
  (x.soleVestingPowerNow ∨ x.modificationRetainedOwnershipControl) ∧
    ¬(x.powerOverIncome ∧ x.grantorOr679TransferorOtherwiseOwner) ∧
    ¬x.disclaimedWithinReasonableTimeAfterNotice

def otherPortion (x : Vesting) : Option Nat :=
  if x.actualCurrentSupport>x.attributableAmount then none
  else some (if x.disclaimedWithinReasonableTimeAfterNotice ||
                (x.powerOverIncome && x.grantorOr679TransferorOtherwiseOwner) ||
                !(x.soleVestingPowerNow || x.modificationRetainedOwnershipControl) then 0
             else if x.supportOnlyAsTrustee then x.actualCurrentSupport else x.attributableAmount)

theorem owner_defeats_income_power (x : Vesting) (n : Nat) :
    otherPortion x=some n ↔ x.actualCurrentSupport≤x.attributableAmount ∧
      (¬HolderEntitled x → n=0) ∧
      (HolderEntitled x → ((x.supportOnlyAsTrustee → n=x.actualCurrentSupport) ∧
        (¬x.supportOnlyAsTrustee → n=x.attributableAmount))) := by
  simp [otherPortion, HolderEntitled];grind

def supportOnly : Maintenance := ⟨true,true,true,false,false,2000,500⟩
def competingPower (otherOwner : Bool) : Vesting := ⟨false,true,true,otherOwner,false,false,0,12000⟩
end TaxLaw.FiduciaryLaw
