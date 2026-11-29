import TaxLaw.AcquiredValue
import TaxLaw.AssetRules
import TaxLaw.Home
namespace TaxLaw.RealLaw
open Lean
open California (Date)
open TaxCode.Individual (Filing)
-- Individual disposition after basis and amount realized are determined.
-- The §1015 gap between the two bases can yield neither gain nor loss.
structure SellerValue where
  amountRealized : Nat
  forGain : Nat
  forLoss : Nat
  deriving Repr,ToJson,FromJson
def realized (x : SellerValue) :=
  if x.forLoss ≤ x.forGain then
    some (Wealth.gainOrLoss ⟨x.forGain,x.forLoss⟩ x.amountRealized) else none
theorem subtract_basis (x : SellerValue) (v : Int) :
    realized x = some v ↔ x.forLoss ≤ x.forGain ∧
      v = (if x.amountRealized > x.forGain then (x.amountRealized:Int) - x.forGain
           else if x.amountRealized < x.forLoss then (x.amountRealized:Int) - x.forLoss else 0) := by
  simp only [realized,Wealth.gainOrLoss]
  split <;> simp <;> omega

structure DurationTest where
  acquisition : Date
  disposed : Date
  under1014 : Bool
  -- Under §1223(2) after the other person's basis carries into this interest.
  earlierAcquisition : Option Date
  deriving Repr,ToJson,FromJson
def validPeriod (x : DurationTest) :=
  x.acquisition.valid && x.disposed.valid2025 && x.acquisition.stamp ≤ x.disposed.stamp &&
  !(x.under1014 && x.earlierAcquisition.isSome) &&
  x.earlierAcquisition.all (fun d => d.valid && d.stamp ≤ x.acquisition.stamp) &&
  (ISO.afterMonths (x.earlierAcquisition.getD x.acquisition) 12).valid
def moreThanYear (x : DurationTest) :=
  if !validPeriod x then none else
    let d := x.earlierAcquisition.getD x.acquisition
    let holds := Assets.holding (.death x.under1014 (ISO.within x.acquisition 12 x.disposed))
    some (holds == .deemLong || x.disposed.stamp > (ISO.afterMonths d 12).stamp)
theorem long_treatment (x : DurationTest) (v : Bool) :
    moreThanYear x = some v ↔ validPeriod x ∧
      (v = true ↔ x.under1014 ∨
        (ISO.afterMonths (x.earlierAcquisition.getD x.acquisition) 12).stamp < x.disposed.stamp) := by
  unfold moreThanYear
  by_cases h : validPeriod x
  · have ok := h
    unfold validPeriod at ok
    cases g : x.under1014
    · simp [h,Assets.holding];grind
    · have e : x.earlierAcquisition = none := by cases j : x.earlierAcquisition <;> simp_all
      simp [h,g,e,Assets.holding,ISO.within] at *
      grind
  · simp [h]

-- Reporting only a few amounts keeps the reply independent of the ledger.
structure Counts where
  gain : Nat
  ceiling : Nat
  depreciation : Nat
  nonqualified : Nat
  excluded : Nat
  taxable : Nat
  deriving Repr,ToJson,DecidableEq
def counts (h : Home.Taxed) : Counts :=
  ⟨h.gain,h.limit,h.depreciationGain,h.nonqualifyingGain,h.excluded,h.recognized⟩
structure Sale where
  filing : Filing
  residence : Home.Sale
  deriving Repr,ToJson,FromJson
def exclusion (ca : Bool) (x : Sale) :=
  (Home.validate x.residence x.filing).toOption.map (fun _ => counts (Home.compute x.residence ca))
def Counted (ca : Bool) (s : Home.Sale) (c : Counts) :=
  let b := if ca then s.state else s.federal
  c.ceiling = Home.limit ca s ∧ c.gain = s.grossProceeds - s.sellingExpenses - b.adjusted ∧
  c.depreciation = min c.gain b.allowedDepreciationAfterMay061997 ∧
  c.nonqualified = min (c.gain-c.depreciation) (Home.allocated (c.gain-c.depreciation) s.periods) ∧
  c.excluded = min c.ceiling (c.gain-c.depreciation-c.nonqualified) ∧ c.taxable + c.excluded = c.gain
theorem not_excluded (ca : Bool) (s : Home.Sale) (v : Counts) :
    counts (Home.compute s ca) = v ↔ Counted ca s v := by
  constructor
  · rintro rfl
    have := (Home.order_and_balance s ca).2.1
    exact ⟨rfl,by simp [counts,Home.compute,Nat.sub_sub],rfl,rfl,
           rfl,this⟩
  · obtain ⟨a,b,c,d,e,f⟩ := v
    simp only [Counted,Nat.sub_sub s.grossProceeds s.sellingExpenses]
    rintro ⟨rfl,rfl,rfl,rfl,rfl,total⟩
    simp only [counts,Home.compute,Counts.mk.injEq,true_and]
    omega
theorem residence_gain (ca : Bool) (x : Sale) (v : Counts) :
    exclusion ca x = some v ↔ Home.validate x.residence x.filing = .ok () ∧ Counted ca x.residence v := by
  unfold exclusion
  cases Home.validate x.residence x.filing <;> simp [Except.toOption,not_excluded]
end TaxLaw.RealLaw
