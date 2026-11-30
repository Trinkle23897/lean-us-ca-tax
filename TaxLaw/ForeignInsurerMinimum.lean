import TaxLaw.ContiguousInsuranceBranch

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)

-- Rates are for tax years beginning in 2025 (Rev. Proc. 2026-19).
-- The recomputation below applies to regular §11 taxation with the
-- same deductions and credits before and after raising ECI. Other
-- taxes, treaty overrides and succeeding-year adjustments need review.
structure CarrierMinimum where
  facts : Insurers.YieldFacts
  grossWorldwide834b : Nat
  allocableWorldwideExpense : Nat
  taxableBeforeIncreaseCents : Int
  tax881BeforeReductionCents : Nat
  base881Ignoring103and894 : Nat
  ordinary11AndNoOtherFloorAdjustments : Bool
  deriving Repr, ToJson, FromJson
def minimumReady (x : CarrierMinimum) :=
  let f := x.facts
  Insurers.verifiedYield f && x.ordinary11AndNoOtherFloorAdjustments &&
    (x.tax881BeforeReductionCents == 0 || x.base881Ignoring103and894 > 0) &&
    (!Insurers.worldYield f || x.grossWorldwide834b == f.worldNetInvestment + x.allocableWorldwideExpense)
def additionalCarrierTax (x : CarrierMinimum) :=
  let before := x.taxableBeforeIncreaseCents
  let raised := before + (Insurers.connected x.facts).increaseCents
  Insurers.usCents raised.toNat - Insurers.usCents before.toNat
def proportion881 (x : CarrierMinimum) :=
  let n := (Insurers.connected x.facts).increaseCents
  let d := x.base881Ignoring103and894 * 100
  (x.tax881BeforeReductionCents*n + d/2)/d
def carrierReduction881 (x : CarrierMinimum) :=
  min (min x.tax881BeforeReductionCents (proportion881 x)) (additionalCarrierTax x)
theorem carrier_reduction_limited (x : CarrierMinimum) :
    carrierReduction881 x ≤ x.tax881BeforeReductionCents ∧ carrierReduction881 x ≤ additionalCarrierTax x := by
  unfold carrierReduction881
  omega

def foreignCarrierRows (x : CarrierMinimum) : List Finding :=
  let f := x.facts
  let ok := minimumReady x
  let bill := Insurers.connected f
  let w := ok && bill.worldwide
  let domestic := ok && !bill.worldwide
  let meanLiability := 50*(f.insuranceLiabilitiesUSOpen + f.insuranceLiabilitiesUSClose)
  let meanAssets := 50*(f.allAssetsOpen + f.allAssetsClose)
  let assetPct := ratioIf ok (Insurers.assetsPerThousand f) 1000
  let p := Insurers.yieldRate f
  let say := instructionIf ok
  let cet := centsIf ok
  [say "Tax ECI under the applicable part of subchapter L and other U.S. income under §881." ++
     reviewIf (!ok) "Check liabilities, positive assets, applicable domestic class, world election, treaty, prior-year adjustments and §11 tax increase.",
   cet bill.beforeOtherAdjustmentsCents,cet bill.requiredAssetsCents,ratioIf ok p.1 p.2,
   cet bill.requiredAssetsCents,cet meanLiability,assetPct,
   say "Use liabilities on U.S. business.",
   instructionIf (ok && f.life) "§816(c) plus the nonduplicated §807(c)(3)–(6) items.",
   instructionIf (ok && !f.life) "Unearned premiums and unpaid losses.",
   assetPct,say "Mean domestic assets for the same part.",
   say "Mean domestic insurance liabilities for those companies.",
   ratioIf domestic p.1 p.2,instructionIf domestic "Net investment income of companies in the same part.",
   instructionIf domestic "Mean assets of those companies.",
   centsIf w bill.statutoryFloorCents,ratioIf w p.1 p.2,amountIf w f.worldNetInvestment,centsIf w meanAssets,
   instructionIf w "Continue worldwide yield in subsequent years until consented revocation.",
   amountIf w f.worldNetInvestment,amountIf w x.grossWorldwide834b,amountIf w x.allocableWorldwideExpense,
   cet (x.tax881BeforeReductionCents-carrierReduction881 x),cet bill.increaseCents,
   amountIf ok x.base881Ignoring103and894,cet (carrierReduction881 x) ++ cet (additionalCarrierTax x),
   say "Apply 2025 domestic percentages from representative data for 2023.",
   say "Apply the implementing rules.",
   say "Check the separate treatment of segregated asset accounts.",
   cet (f.actualConnectedIncome*100-bill.statutoryFloorCents) ++
     say "Retain actual investment income above the floor for subsequent-year adjustments.",
   say "Check domestic subsidiary investments.",
   instructionIf (ok && !f.life) "Use separate categories to the extent prescribed for part II."]

def foreignCarrier2025 (world : Bool) : CarrierMinimum :=
  ⟨Insurers.yieldDemo false world,750000,250000,24000000,6000000,200000,true⟩
def carrierFundingLoss := {foreignCarrier2025 false with taxableBeforeIncreaseCents := -5000000}
theorem worldwide_yield_changes_overlap :
    proportion881 (foreignCarrier2025 false) = 2179200 ∧
    carrierReduction881 (foreignCarrier2025 false) = 1525440 ∧
    carrierReduction881 (foreignCarrier2025 true) = 0 ∧
    carrierReduction881 carrierFundingLoss = 475440 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
