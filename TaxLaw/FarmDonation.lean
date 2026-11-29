import TaxLaw.FarmGiftYears
namespace TaxLaw.Sections
open Lean
open Charity
-- Demonstration holds company parameters at Cases.company.
-- Sole 2025 direct gift of a perpetual habitat restriction on
-- appreciated long-term realty to a public donee under both codes.
-- No passthrough tiers, ordinary gain, adjacent enhancement, credits,
-- debts, NOL, land transfers or other contributions.
structure Farm where
  land : Charity.Land
  alsoEligible24357_7b : Bool
  farmIncome : Nat
  grossIncome : Nat
  availableForAgriculture : Bool
  mustKeepAvailable : Bool
  stockEverTradable : Bool
  fmvBefore : Nat
  fmvAfter : Nat
  federalBasis : Nat
  stateBasis : Nat
  appraisalProofsAndFixedCompanyFactsVerified : Bool
  deriving Repr,ToJson,FromJson
structure PartialLand where
  allocatedBasis : Nat
  leftOnLand : Nat
  special : Bool
  beforeLimit : Nat
  claimed : Nat
  remainder : Nat
  lastCarryYear : Option Nat
  deriving Repr,ToJson
def limits (ca extra : Bool) (b : Int) (v total part : Nat) : PartialLand :=
  let special := specialCorporate ca true extra false
  let gross := if ca then stateCorporationProperty v part else v
  let two := corporationGiftLimit ca true extra false b 0 gross
  let claim := two.1+two.2
  ⟨part,total-part,special,gross,claim,gross-claim,
    if claim < gross then some (if special then 2040 else 2030) else none⟩

theorem carry_farm (ca eligible : Bool) (b : Int) (v whole part : Nat) :
    let t := limits ca eligible b v whole part
    t.claimed + t.remainder = t.beforeLimit ∧
    (ca → t.claimed ≤ min part (pct b.toNat 1) ∧ t.lastCarryYear ≠ some 2040) ∧
    (t.lastCarryYear = some 2040 ↔ !ca ∧ eligible ∧ b.toNat < v) := by
  cases ca <;> cases eligible <;>
    simp [limits,corporationGiftLimit,corporateRoom,specialCorporate,stateCorporationProperty] <;> grind

structure Fields where
  federalGift : PartialLand
  californiaGift : PartialLand
  tax : Corp.Both
  deriving Repr,ToJson
def farming (p : Farm) : Except String Fields := do
  let .relativelyNaturalHabitat := p.land.purpose | throw "Habitat easement only"
  if p.land.interest != .perpetualUseRestriction || p.land.districtExteriorRestriction ||
     !qualifies p.land || !corporateLand (p.land,p.alsoEligible24357_7b) ||
     !p.appraisalProofsAndFixedCompanyFactsVerified || p.farmIncome > p.grossIncome ||
     p.grossIncome < 100000 || p.grossIncome > 280000 || p.fmvAfter == 0 ||
     p.fmvBefore ≤ p.fmvAfter || p.fmvBefore ≤ max p.federalBasis p.stateBasis then
    throw "Verify land, organizations, conservation, certification, values and ordinary 2025 company"
  let v := p.fmvBefore-p.fmvAfter
  let allocate := fun total => dividedBasis total v p.fmvBefore
  let some a := allocate p.federalBasis | throw "Exact allocation required"
  let some b := allocate p.stateBasis | throw "Exact allocation required"
  let ok := fullLimit true (farmer p.farmIncome p.grossIncome)
                p.availableForAgriculture p.mustKeepAvailable p.stockEverTradable
  let f := Cases.company
  let ca := limits true ok f.operatingProfit v p.stateBasis b
  let amendedCA := {f with stateAdjustmentBeforeSourcing := -(ca.claimed:Int)}
  let before ← Corp.calculate amendedCA
  let us := limits false ok before.federal.beforeLoss v p.federalBasis a
  let both ← Corp.calculate {amendedCA with federalAdjustment := -(us.claimed:Int)}
  return ⟨us,ca,both⟩

def farmSample (one : Nat) : Farm :=
  ⟨(landSample false).land,true,140000+one,280000,true,true,false,200000,150000,80000,80000,true⟩
end TaxLaw.Sections
