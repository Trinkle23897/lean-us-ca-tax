import TaxLaw.InsuranceCorporationTax

namespace TaxLaw.CorporateEarningsLaw
open Lean
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

-- Domestic C taxpayer with no federal inclusion from this event.
-- A later distribution in CaptiveGroupYear occurs after 2025.
-- For a §332 liquidation exclude overlapping §24455 credits from
-- the deemed dividend before computing the §24410 allowance.
structure CaliforniaInsuranceAdjustment where
  event : InsurerQuestion
  company : Corp.Corporation2025
  expenses24425Disallowed : Nat
  federalTreatmentTimingAndGroupEffectsEstablished : Bool
  deriving Repr, FromJson, ToJson
structure InsuranceTaxResult where
  assetGainCalifornia : Nat
  grossDeemedDividend : Nat
  alreadyTaxed24455 : Nat
  deduction24410 : Nat
  californiaAddition : Nat
  company : CompanyTaxes
  deriving Repr, ToJson, DecidableEq
def taxableInsuranceItem (q : InsurerQuestion) : Option (Nat × Nat × Option BondLaw.InsurerPayment) :=
  match q with
  | .deemed24455 x => do
      guard (inclusionSettled x && x.recipient.corporateRecipient)
      return (0,actual24455 x,some x.recipient)
  | .transfer24465 x => do
      guard (qualifiedTransfer24465 x && x.transferred.year ≤ 2025 &&
        ((x.event == .formation351 && x.toInsurer && !x.fromInsurer) ||
         (x.event == .liquidation332 && x.fromInsurer && !x.toInsurer)) &&
        x.businessIncome && x.recognizedYearApportionmentBP == 10000 &&
        x.liquidatingParentDeduction.all (fun t => t.firm.startYear == 2025 && t.corporateRecipient))
      return (recognizedNow x 2025,if x.transferred.year == 2025 then dividendFromLiquidation x else 0,
        x.liquidatingParentDeduction)
def insuranceAddition (q : CaliforniaInsuranceAdjustment) : Option InsuranceTaxResult := do
  guard (Payout.commonC q.company && q.federalTreatmentTimingAndGroupEffectsEstablished)
  let (gain,paid,facts) ← taxableInsuranceItem q.event
  let overlap := match q.event with
    | .deemed24455 _ => 0
    | .transfer24465 x => if x.transferred.year == 2025 then x.liquidationOverlap24455 else 0
  let available := paid-overlap
  let deduction ← if available == 0 then some 0 else facts.bind (fun f => allowanceDollars f available)
  let addition := gain+(available-deduction)+q.expenses24425Disallowed
  let taxes ← (Corp.calculate (Payout.gainCompany q.company 0 addition)).toOption
  return ⟨gain,paid,overlap,deduction,addition,companyTaxLines taxes⟩
def insurerCompanyRule (k : String) (q : CaliforniaInsuranceAdjustment) :
    Option (Resolution InsuranceTaxResult) :=
  if k == (insurerPlan q.event).source then (insuranceAddition q).map fun r => .onlyWhen true r r else none
theorem insurerCompany_cases (k : String) (q : CaliforniaInsuranceAdjustment) (v : InsuranceTaxResult) :
    resolve (insurerCompanyRule k) q = some v ↔ permits (insurerCompanyRule k) q v :=
  prescribed_effect _ _ _
def groupDividendCase : CaliforniaInsuranceAdjustment := ⟨.deemed24455 (premiumGroup 50001),Cases.company,0,true⟩
def activeInsurerSale : CaliforniaInsuranceAdjustment := ⟨.transfer24465 insurerSale,Cases.company,0,true⟩
def woundUpInsurer : InsurerTransaction :=
  {insurerSale with
   transferred := ⟨2025,9,1⟩,event := .liquidation332,fromInsurer := true,toInsurer := false,
   fromPart11TaxpayerOrCombinedMember := false,changes := {},distributorEarnings := 50000,
   liquidationOverlap24455 := 10000,liquidatingParentDeduction := some (premiumGroup 50001).recipient}
def liquidationCost : CaliforniaInsuranceAdjustment :=
  ⟨.transfer24465 woundUpInsurer,Cases.company,0,true⟩
def insurerYearLines (q : CaliforniaInsuranceAdjustment) :=
  (insuranceAddition q).map fun r => (r.assetGainCalifornia,r.grossDeemedDividend,r.deduction24410,r.californiaAddition)
theorem actual_insurance_income :
    insurerYearLines groupDividendCase = some (0,40000,13600,26400) ∧
    insurerYearLines activeInsurerSale = some (39000,0,0,39000) ∧
    insurerYearLines liquidationCost = some (0,50000,13600,26400) := by decide +kernel
end TaxLaw.CorporateEarningsLaw
