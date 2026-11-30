import TaxLaw.SubsidiaryLiquidation
import TaxLaw.InsurerTransfer

namespace TaxLaw.CorporateEarningsLaw
open Lean
open California (Date)

-- Pub. L. 99-514 §633(a),(c),(d) as incorporated by RTC §24461.
-- The input gain is only the gain attributable to the amendments.
-- Group values, qualified persons, binding contracts and early
-- actions include the prescribed attribution and timing rules.
inductive TransitionAction where
  | liquidating | saleOrExchange | nonliquidating | purchase338
  deriving DecidableEq, Repr, FromJson, ToJson
structure GeneralUtilitiesDates where
  action : TransitionAction
  on : Date
  completed : Option Date := none
  pursuantToPlan : Option Date := none
  qualifyingActionsBefore19851120 : Bool := false
  controllingPurchaseOrSaleOfAssetsUnderPreAugustContracts : Bool := false
  qspUnderPreAugustContract : Bool := false
  valueAtPlan : Nat := 0
  valueAugust1986 : Nat := 0
  majorityHeldByQualifiedGroupContinuously : Bool := false
  longerOwnershipRuleMet : Bool := false
  ordinaryOrShortHeldItemOrAbusiveGain : Bool := false
  claimedOtherTransition : Bool := false
  gainOrLoss : Int
  historyClassAndTransitionRulesConfirmed : Bool
  deriving Repr, FromJson, ToJson
def earlyCompletion (x : GeneralUtilitiesDates) (limit : Nat) :=
  x.completed.any (fun d => d.stamp < limit)
def dateCovered633 (x : GeneralUtilitiesDates) :=
  match x.action with
  | .liquidating | .saleOrExchange => x.on.stamp ≥ 19860801 && !earlyCompletion x 19870101
  | _ => x.on.stamp ≥ 19870101
def grandfathered633 (x : GeneralUtilitiesDates) : Bool :=
  match x.action with
  | .purchase338 => x.qspUnderPreAugustContract && x.on.stamp < 19880101
  | _ => earlyCompletion x 19880101 && (x.qualifyingActionsBefore19851120 ||
    x.pursuantToPlan.any (fun (s : Date) => s.stamp < 19860801) ||
    x.controllingPurchaseOrSaleOfAssetsUnderPreAugustContracts)
def transitionSmallFirm (x : GeneralUtilitiesDates) :=
  let independent := x.action == .purchase338 || x.action == .nonliquidating
  let grouped := if independent then x.on.stamp < 19880331
    else x.pursuantToPlan.any (fun s => s.stamp < 19880331)
  (if independent then x.on.stamp < 19890101 else earlyCompletion x 19890101) &&
    (grouped || x.longerOwnershipRuleMet) && x.majorityHeldByQualifiedGroupContinuously &&
    !x.ordinaryOrShortHeldItemOrAbusiveGain && max x.valueAtPlan x.valueAugust1986 ≤ 10000000
def excluded633 (x : GeneralUtilitiesDates) :=
  if !dateCovered633 x || grandfathered633 x then 5000000
  else if transitionSmallFirm x then min 5000000 (10000000-max x.valueAtPlan x.valueAugust1986)
  else 0
def valid633 (x : GeneralUtilitiesDates) :=
  x.historyClassAndTransitionRulesConfirmed && x.on.valid &&
    x.completed.all (fun d => d.valid && x.on.stamp ≤ d.stamp) &&
    x.pursuantToPlan.all (fun d => d.valid && d.stamp ≤ x.on.stamp)
theorem transition_is_closed (x : GeneralUtilitiesDates)
    (ok : valid633 x) (days : x.on.stamp ≥ 19890101) : excluded633 x = 0 := by
  have never (t : Nat) (ht : t ≤ 19890101) : earlyCompletion x t = false := by
    simp [valid633] at ok
    unfold earlyCompletion
    cases h : x.completed <;> simp_all <;> omega
  have h87 := never 19870101 (by omega)
  have h88 := never 19880101 (by omega)
  have h89 := never 19890101 (by omega)
  have h1 : x.on.stamp ≥ 19860801 := by omega
  have h2 : x.on.stamp ≥ 19870101 := by omega
  have h3 : ¬x.on.stamp < 19880101 := by omega
  have h4 : ¬x.on.stamp < 19890101 := by omega
  cases h : x.action <;> simp [excluded633,dateCovered633,grandfathered633,transitionSmallFirm,
    h,h87,h88,h89,h1,h2,h3,h4]
def closingHistory : GeneralUtilitiesDates :=
  {action := .liquidating,on := singleWindup.on,completed := some singleWindup.through,
   pursuantToPlan := some singleWindup.adopted,gainOrLoss := 40000,historyClassAndTransitionRulesConfirmed := true}
def smallEnding1988 : GeneralUtilitiesDates :=
  {closingHistory with
   on := ⟨1988,12,31⟩,completed := some ⟨1988,12,31⟩,pursuantToPlan := some ⟨1988,3,30⟩,
   valueAtPlan := 6000000,valueAugust1986 := 7500000,majorityHeldByQualifiedGroupContinuously := true}
theorem controlling_value_and_required_history :
    valid633 smallEnding1988 ∧ excluded633 smallEnding1988 = 2500000 ∧
    excluded633 {smallEnding1988 with pursuantToPlan := some ⟨1988,3,31⟩} = 0 ∧
    excluded633 {smallEnding1988 with completed := some ⟨1989,1,1⟩} = 0 :=
  by decide +kernel

structure WaterReceipt where
  on : Date
  coveredShareholderAssessment : Bool
  income : Nat
  deriving Repr, FromJson, ToJson
structure WaterDistrictTransfer where
  formed : Date
  start : Date
  title : Date
  finish : Date
  mutualFederal501c12TaxableHere : Bool
  district61100 : Bool
  substantiallyAllAssetsSolelyForServiceAssumption : Bool
  receipts : List WaterReceipt
  fullIncomeHistoryAndLegalOrBeneficialVestingVerified : Bool
  deriving Repr, FromJson, ToJson
def waterFacts (x : WaterDistrictTransfer) : Reorg.TransferWater :=
  let begin := (anniversaryBefore x.start 1).stamp
  let period := x.receipts.filter (fun s => begin ≤ s.on.stamp && s.on.stamp ≤ x.finish.stamp)
  ⟨x.formed.stamp,x.mutualFederal501c12TaxableHere,x.district61100,
    x.substantiallyAllAssetsSolelyForServiceAssumption,x.title.stamp,
    ((period.filter (·.coveredShareholderAssessment)).map (·.income)).sum,(period.map (·.income)).sum⟩
def validDistrict (x : WaterDistrictTransfer) :=
  x.fullIncomeHistoryAndLegalOrBeneficialVestingVerified && (waterFacts x).duringPeriod > 0 &&
    [x.formed,x.start,x.title,x.finish,anniversaryBefore x.start 1].all Date.valid &&
    x.formed.stamp ≤ x.start.stamp && x.start.stamp ≤ x.title.stamp && x.title.stamp ≤ x.finish.stamp &&
    x.receipts.all (fun s => s.on.valid && x.formed.stamp ≤ s.on.stamp)
def districtExempt (x : WaterDistrictTransfer) := validDistrict x && Reorg.specialWater (waterFacts x)
theorem modern_title_ineligible (x : WaterDistrictTransfer) (newer : 20080101 < x.title.stamp) :
    districtExempt x = false := by
  have h : ¬ x.title.stamp ≤ 20080101 := by omega
  simp [districtExempt,Reorg.specialWater,waterFacts,h]
def districtReceipts (paid : Nat) : WaterDistrictTransfer :=
  ⟨⟨1977,9,25⟩,⟨2007,7,1⟩,⟨2008,1,1⟩,⟨2008,1,2⟩,true,true,true,
    [⟨⟨2006,6,30⟩,false,100000⟩,⟨⟨2006,7,1⟩,true,paid⟩,⟨⟨2008,1,2⟩,false,100000-paid⟩],true⟩
theorem water_transfer_bounds :
    districtExempt (districtReceipts 85000) ∧ !districtExempt (districtReceipts 84999) ∧
    !districtExempt {districtReceipts 85000 with formed := ⟨1977,9,26⟩} ∧
    !districtExempt {districtReceipts 85000 with title := ⟨2008,1,2⟩} := by decide +kernel
end TaxLaw.CorporateEarningsLaw
