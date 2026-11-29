import TaxLaw.GeneralCreditLimits
namespace TaxLaw.ExpenseLaw
open Lean
/-- Amount allocated to taxpayer by ownership interest if
    jointly held. One year's otherwise capital costs, net of
    any access credit on the same costs. State result here is
    for corporations (RTC §24383). Its state accessibility
    standards take priority over federal standards. -/
structure Removal where
  ownedOrLeasedInTrade : Bool
  federalFacilityOrPublicTransport : Bool
  repairRemodelOrEmergencyRefugeActuallyUsed : Bool
  improvesAccessForDisabledOrElderly : Bool
  stateStandard : Option Bool
  satisfiesFederalStandards : Bool
  timelyElection : Bool
  paidYear : Nat
  completedYear : Nat
  costShare : Nat
  creditOnSameCost : Nat
  deriving Repr, ToJson, FromJson

def standards (ca : Bool) (x : Removal) :=
   if ca then x.completedYear≥1977 && x.repairRemodelOrEmergencyRefugeActuallyUsed &&
        x.stateStandard.getD x.satisfiesFederalStandards
   else x.federalFacilityOrPublicTransport && x.satisfiesFederalStandards

structure RemovalResult where
  year : Nat
  insteadOfDepreciation : Nat
  remainingCapital : Nat
  deriving Repr, DecidableEq, ToJson

def removeBarrier (ca : Bool) (x : Removal) : Option RemovalResult :=
 if x.creditOnSameCost≤x.costShare && x.timelyElection && x.ownedOrLeasedInTrade &&
      x.improvesAccessForDisabledOrElderly && standards ca x then
    let cost := x.costShare-x.creditOnSameCost
    some ⟨if ca then x.completedYear else x.paidYear,min 15000 cost,cost-15000⟩
 else none

def RemovalRule (ca : Bool) (x : Removal) (v : RemovalResult) :=
   x.timelyElection ∧ x.ownedOrLeasedInTrade ∧ x.improvesAccessForDisabledOrElderly ∧
   (ca → x.completedYear≥1977 ∧ v.year=x.completedYear ∧ x.repairRemodelOrEmergencyRefugeActuallyUsed ∧
       (x.stateStandard=some true ∨ (x.stateStandard=none ∧ x.satisfiesFederalStandards))) ∧
   (¬ca → x.federalFacilityOrPublicTransport ∧ x.satisfiesFederalStandards ∧ v.year=x.paidYear) ∧
   v.insteadOfDepreciation+v.remainingCapital+x.creditOnSameCost=x.costShare ∧
   v.insteadOfDepreciation≤15000 ∧ (v.remainingCapital>0 → v.insteadOfDepreciation=15000)

theorem no_basis_for_credit (ca : Bool) (x : Removal) (v : RemovalResult) :
    removeBarrier ca x=some v ↔ RemovalRule ca x v := by
  obtain ⟨a,b,c⟩ := v
  cases ca <;> cases h : x.stateStandard <;> simp [removeBarrier,RemovalRule,standards,h] <;> grind

def renovate (credit : Nat) : Removal :=
  ⟨true,true,true,true,none,true,true,2025,2026,20000,credit⟩

theorem pay_or_complete :
    removeBarrier false (renovate 5000)=some ⟨2025,15000,0⟩ ∧
    removeBarrier true (renovate 125)=some ⟨2026,15000,4875⟩ := by decide +kernel
end TaxLaw.ExpenseLaw
