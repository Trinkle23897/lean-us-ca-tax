import TaxLaw.TradeWages
namespace TaxLaw.TradeParts
open Lean
open QBI California

theorem held_at_close (a : Asset) :
    0 < capital a ↔ 0 < a.unadjustedBasis ∧ a.tangibleDepreciable ∧ a.availableHeldAtClose ∧
      a.businessUseThisYear ∧ a.placed.valid ∧ a.placed.year ≤ 2025 ∧
      (20251231 ≤ (ISO.afterMonths a.placed 120).stamp ∨ 2025 ≤ a.lastFull168YearExcludingADS) ∧
      (a.boughtWithin60AndDisposedWithin120OfAcquisition → a.daysUsed < 45 → a.demonstratedOtherPrincipalPurpose) := by
  simp [capital,liveAtClose,rapid]; grind

-- Reg. §1.199A-2(c)(2),(3). One replacement item, all business
-- use. The recovery endpoints, prior UBIA and valid deferral are
-- established independently. Additional nonlike property gets FMV.
structure Replacement where
  oldPlaced : Date
  lastFullYearForCarriedPortion : Nat
  asset : Asset
  relinquishedUBIA : Nat
  fairValueAcquired : Nat
  fairValueExchanged : Nat
  moneyAndUnmatchedPropertyGiven : Nat
  moneyAndUnmatchedPropertyReceived : Nat
  deriving Repr, ToJson, FromJson

def excessBoot (x : Replacement) :=
  x.moneyAndUnmatchedPropertyReceived - (x.fairValueExchanged-x.fairValueAcquired)
def deferredUBIA (x : Replacement) :=
  x.relinquishedUBIA+x.moneyAndUnmatchedPropertyGiven-excessBoot x
def continuation (x : Replacement) : Asset :=
  {x.asset with placed := x.oldPlaced, unadjustedBasis := min (deferredUBIA x) x.relinquishedUBIA,
                lastFull168YearExcludingADS := x.lastFullYearForCarriedPortion}
def increment (x : Replacement) : Asset :=
  {x.asset with unadjustedBasis := deferredUBIA x-x.relinquishedUBIA}
def slices (x : Replacement) := [continuation x,increment x]

theorem distinct_lives (x : Replacement) :
    ((slices x).map Asset.unadjustedBasis).sum = deferredUBIA x ∧
    (x.moneyAndUnmatchedPropertyReceived ≤ x.fairValueExchanged-x.fairValueAcquired →
      deferredUBIA x = x.relinquishedUBIA+x.moneyAndUnmatchedPropertyGiven) ∧
    (liveAtClose (continuation x) = false →
      ((slices x).map capital).sum = capital (increment x) ∧
        capital (increment x) ≤ x.moneyAndUnmatchedPropertyGiven) := by
  constructor
  · simp [slices,continuation,increment]; omega
  constructor
  · simp only [deferredUBIA,excessBoot]; omega
  intro h
  have z : capital (continuation x) = 0 := (limits_on_bases _ 0 0 false).1 (.inr h)
  constructor
  · simp [slices,z]
  · unfold capital; split <;> simp [increment,deferredUBIA] <;> omega

-- §1.199A-2(a)(3)(iv). Input the actual §743(b) adjustment
-- and the recomputation replacing adjusted basis with UBIA.
def excess743 (actual usingUBIA : Int) :=
  max (-(actual.natAbs:Int)) (min (actual.natAbs:Int) usingUBIA)
def partnerCapital (base : Nat) (items : List (Int × Int)) :=
  ((base:Int)+(items.map (fun e => excess743 e.1 e.2)).sum).toNat

theorem both_signs (base : Nat) (a x : Int) :
    (excess743 a x).natAbs ≤ a.natAbs ∧
    (x.natAbs ≤ a.natAbs → excess743 a x = x) ∧
    (x ≤ 0 → partnerCapital base [(a,x)] ≤ base) := by
  simp only [partnerCapital,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,excess743]; omega

theorem buyer_examples :
    partnerCapital 300000 [(100000,50000)] = 350000 ∧
    partnerCapital 300000 [(-50000,-100000)] = 250000 := by decide +kernel
end TaxLaw.TradeParts
