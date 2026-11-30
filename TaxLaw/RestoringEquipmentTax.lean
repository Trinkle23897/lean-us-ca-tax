import TaxLaw.ManufacturerPurchaseLimit
namespace TaxLaw.SaleExemptionsLaw
open Lean
open California
/-! Preserve separately the amounts wrongly exempt from the start
and amounts properly exempt until a disqualifying first-year use.
A statutory right to interest is reported without imputing a rate. -/
structure ClaimRecord where
 goods : Machinery
 certifiedAmountOnWhichExemptionWasTaken : Nat
 firstRemovalConversionOrWrongUse : Option Date
 deriving Repr,ToJson,FromJson

def removal (x : ClaimRecord) :=
 (x.firstRemovalConversionOrWrongUse.filter (fun d => d.stamp<x.goods.day.stamp+10000)).map Date.stamp

def approvedPurchase (x : ClaimRecord) :=
 x.goods.day.valid2025 && allowedAsset x.goods &&
 x.certifiedAmountOnWhichExemptionWasTaken ≤ x.goods.taxableConsideration &&
 x.firstRemovalConversionOrWrongUse.all (fun d=>d.valid && d.stamp≥x.goods.day.stamp)

def initiallyQualified (x : ClaimRecord) :=
 min (rateOnPart x.goods).eligibleBase x.certifiedAmountOnWhichExemptionWasTaken

structure Repayment where
 purchaseDay : Nat
 excessAtPurchase : Nat
 firstDisqualifyingEvent : Option Nat
 recoveredAtEvent : Nat
 retained : Nat
 salesTaxAndApplicableInterest : Bool
 deriving Repr,DecidableEq,ToJson

def recovery (x : ClaimRecord) (d : Option Nat) : Repayment :=
 let eligible := initiallyQualified x
 let excess := x.certifiedAmountOnWhichExemptionWasTaken-eligible
 let back := if d.isSome then eligible else 0
 ⟨x.goods.day.stamp,excess,d,back,eligible-back,excess+back>0⟩

def removalAndInterest (x : ClaimRecord) :=
 if approvedPurchase x then some (recovery x (removal x)) else none

theorem one_recovery_per_dollar (x : ClaimRecord) (v : Repayment) :
 removalAndInterest x=some v ↔
 approvedPurchase x ∧ v.purchaseDay=x.goods.day.stamp ∧
 v.firstDisqualifyingEvent=removal x ∧
 v.excessAtPurchase+v.recoveredAtEvent+v.retained=x.certifiedAmountOnWhichExemptionWasTaken ∧
 v.recoveredAtEvent+v.retained=initiallyQualified x ∧
 (if v.firstDisqualifyingEvent.isSome then v.retained=0 else v.recoveredAtEvent=0) ∧
 (v.salesTaxAndApplicableInterest ↔ v.recoveredAtEvent+v.excessAtPurchase>0) := by
 have cap : initiallyQualified x≤x.certifiedAmountOnWhichExemptionWasTaken := Nat.min_le_right ..
 cases v
 cases h : removal x <;> simp [removalAndInterest,recovery,h] <;> grind

def removeBattery (lastDay : Bool) : ClaimRecord :=
 ⟨batteryStorage false,90000,some (if lastDay then ⟨2026,11,30⟩ else ⟨2026,12,1⟩)⟩

theorem separate_tax_events :
 removalAndInterest (removeBattery true)=some ⟨20251201,50000,some 20261130,40000,0,true⟩ ∧
 removalAndInterest (removeBattery false)=some ⟨20251201,50000,none,0,40000,true⟩ := by decide +kernel

theorem factory_and_corporate_group :
 (Products.factory (Products.mine 500000)).toOption.map Products.MachineReceipt.includingRecaptureCents = some 74250 ∧
 (Products.factory (Products.mine 500001)).toOption.map Products.MachineReceipt.includingRecaptureCents = some 90000 ∧
 (Products.factory {Products.mine 500001 with exception25128c1:=none}).toOption=none :=
 Products.manufacturing_link
end TaxLaw.SaleExemptionsLaw
