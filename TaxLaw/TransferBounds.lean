import TaxLaw.ReplacementTerms
namespace TaxLaw.Conditional
open Lean
open Quoted Replacement California
set_option maxRecDepth 20000

-- §69(b)(3) takes priority over (b)(1). Do not apply the
-- latter in isolation when the comparable portion costs less
-- than the adjusted base. Whole dollar inputs, cents output.
theorem above_basis (old cash price extra : Nat) (h : old ≤ price) :
    let limit := 120*cash
    let p := 100*price
    interpret (.implication transfer120) (some true) (given (decide (p ≤ limit))) =
        implied (decide (p ≤ limit)) ∧
    interpret (.implication exceeds120) (some true) (given (decide (limit < p))) =
        implied (decide (limit < p)) ∧
    (p ≤ limit → localBase old cash price extra = 100*(old+extra)) ∧
    (limit < p → localBase old cash price extra = 100*(old+extra) + (p-limit)) := by
  refine ⟨consequences transfer120 (by decide) _,consequences exceeds120 (by decide) _,?_⟩
  unfold localBase
  split <;> omega

theorem cheaper_replacement (old cash price extra : Nat) :
    interpret (.implication lessThanPrior) (some true) (given (decide (price < old))) =
      implied (decide (price < old)) ∧
    (price < old → localBase old cash price extra = 100*(price+extra)) := by
  refine ⟨consequences lessThanPrior (by decide) _,?_⟩
  intro h; simp [localBase,h]; omega

theorem different_rebuild (d : Disaster) (same : d.sameCounty) :
    interpret (.implication sameFire) (some true) (given (sameEligible d)) = implied (sameEligible d) ∧
    (estimate d).reassessOriginalRetainItsBaseBar70c = sameEligible d := by
  refine ⟨consequences sameFire (by decide) _,?_⟩
  simp [estimate,otherEligible,same]

-- Operative limits. These are conditions on *the amendments*,
-- not a retrospective reconstruction of the superseded rules.
structure Vintages where
  baseline : Bool
  chapter1053 : Bool
  chapter317 : Bool
  from2012Lien : Bool
  emergency : Bool
  camp : Bool
  deriving Repr,DecidableEq

def amendments (day replacement : Date) (fiscalStart : Nat) : Vintages :=
  ⟨19850701 ≤ replacement.stamp, 19911020 ≤ day.stamp && 1991 ≤ fiscalStart,
    20030701 ≤ day.stamp && 2003 ≤ fiscalStart,2012 ≤ fiscalStart,2015 ≤ fiscalStart,2018 ≤ fiscalStart⟩

theorem all_recent (day replacement : Date) (y : Nat) (h : 20030701 ≤ day.stamp)
    (k : day.stamp ≤ replacement.stamp) (hy : 2018 ≤ y) :
    amendments day replacement y = ⟨true,true,true,true,true,true⟩ := by
  simp [amendments]; omega

theorem covid_dates (d : Date) :
    emergencyWindow d ↔ 20200304 ≤ d.stamp ∧ d.stamp ≤ min 20230228 20220304 := by
  simp [emergencyWindow]

theorem two_extensions (d : Date) :
    let expires := emergencyWindow (ISO.afterMonths d 60)
    let thenDamaged := emergencyWindow d
    interpret (.implication deadlineExtension) (some true) (given expires) = implied expires ∧
    interpret (.implication damageExtension) (some true) (given thenDamaged) = implied thenDamaged ∧
    sameYears d .ordinary = (if expires || thenDamaged then 7 else 5) ∧
    sameYears d .cedarWithSanDiegoOrdinance = 7 := by
  refine ⟨consequences deadlineExtension (by decide) _,consequences damageExtension (by decide) _,?_⟩
  simp [sameYears,or_comm]

theorem special_fire (d : Date) :
    let ok := decide (20181101 ≤ d.stamp ∧ d.stamp ≤ 20181120)
    interpret (.implication campExtension) (some true) (given ok) = implied ok ∧
    (∀ tag, sameYears d tag = 8 ↔ ok ∧ tag = .camp) := by
  refine ⟨consequences campExtension (by decide) _,?_⟩
  intro tag
  simp [sameYears]
  grind
end TaxLaw.Conditional
