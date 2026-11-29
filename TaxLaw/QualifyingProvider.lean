import TaxLaw.EffectiveCare
namespace TaxLaw.ParentLaw
open Lean
open PersonalCredit
open TaxCode.Individual (Filing)
def careTest (ca : Bool) (e : CareEvent) :=
  let young := e.under13AndEligibleAtService ∨ ca ∧ e.caOnlyUnder13NeverMarriedParentsApartSupportCustodyAndLongerStay
  e.forGainfulWork ∧ !e.overnightCamp ∧ (ca → e.inCA) ∧
  !e.paidDependentSpouseOrParentOfUnder13 ∧
  (∀ a, e.paidOwnChildAge = some a → 19 ≤ a) ∧ e.providerInfoOrDiligenceEstablished ∧
  (young ∨ e.disabledSpouseOrEligiblePersonSharesHomeOverHalf) ∧
  (6 < e.nonresidentClientsAtFacility ∧ e.facilityCompensated → e.compliesWithLocalRules) ∧
  (e.outsideHome ∨ 6 < e.nonresidentClientsAtFacility ∧ e.facilityCompensated →
     young ∨ e.eightHoursAtHomeRegularly)
theorem qualified_at_service (ca : Bool) (e : CareEvent) (v : Bool) :
   some (coveredCare ca e) = some v ↔ (v = true ↔ careTest ca e) := by
  have k : !e.paidOwnChildAge.any (· < 19) ↔ ∀ a, e.paidOwnChildAge = some a → 19 ≤ a := by
    cases e.paidOwnChildAge <;> simp
  simp only [Option.some.injEq,coveredCare,excludedProvider,careTest,←k]
  grind
deriving instance Repr,ToJson,FromJson for CareBill
def claimedCosts (ca : Bool) (x : CareBill) := ((x.bills.filter (coveredCare ca)).map (·.paid)).sum
def actualCosts (ca : Bool) (x : CareBill) :=
  if x.offsetAgainstListedCosts ≤ claimedCosts ca x && x.offsetAgainstListedCosts ≤ x.excludedBenefits
    then some (allowedCost ca x) else none
theorem applied_to_invoice (ca : Bool) (x : CareBill) (v : Nat) :
   actualCosts ca x = some v ↔ v + x.offsetAgainstListedCosts = claimedCosts ca x ∧
       x.offsetAgainstListedCosts ≤ x.excludedBenefits := by
  have p : allowedCost ca x = claimedCosts ca x - x.offsetAgainstListedCosts := rfl
  simp [actualCosts,p]; omega

-- The amount before tax-liability limits. Both the expense pool and
-- the statutory ceiling need an offset. CA also limits the federal
-- credit to qualifying local costs and CA taxable earnings.
def baseCare (x : CareBill) (paid : Nat) : Nat :=
  let ceiling := 3000 * min x.persons 2 - x.excludedBenefits
  let wages := if x.effectiveFiling == .mfj then min x.earned x.spouseEarned else x.earned
  min (min ceiling paid) wages
def share (agi : Int) : Int := if agi ≤ 40000 then 50 else if agi ≤ 70000 then 43 else 34
def calculated (ca : Bool) (x : CareBill) (paid : Nat) :=
  if x.effectiveFiling == .mfs || (ca && x.federalAGI > 100000) then 0 else
  let percent := creditRate false ⟨⟨2025,1,1⟩,x.effectiveFiling,x.federalAGI⟩
  let raw := California.percent (baseCare x paid) percent
  (if ca then California.percent raw (share x.federalAGI) else raw) + x.priorYearCredit
def tentativeCare (ca : Bool) (x : CareBill) : Option Int :=
   (actualCosts ca x).map (calculated ca x)
theorem annual_care (ca : Bool) (x : CareBill) (v : Int) :
    tentativeCare ca x = some v ↔ ∃ n, n+x.offsetAgainstListedCosts = claimedCosts ca x ∧
      x.offsetAgainstListedCosts ≤ x.excludedBenefits ∧ calculated ca x n = v := by
   simp [tentativeCare,Option.map_eq_some_iff,applied_to_invoice,and_assoc]
def paidCenter (here : Bool) : CareBill := ⟨.hoh,70000,1,[(center here).event],70000,0,0,0,0⟩
end TaxLaw.ParentLaw
