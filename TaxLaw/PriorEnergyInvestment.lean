import TaxLaw.EnergyAssetLimits

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

def energyCashGrantRows (x : LegacyInvestment) : CreditRows :=
  let grant := assetGrant x
  let now := assetDetailsKnown x && x.grantReceivedThisYear > 0
  let earlier := now && x.grantEarlierDetermined > 0
  [[note grant "Section 1603 grant property."],
   [money grant 0,note grant "Exclude §§45 and 48 in the grant year and later years."],
   [money earlier x.grantEarlierDetermined],
   [money earlier x.grantEarlierApplied],
   [money earlier (x.grantEarlierDetermined-x.grantEarlierApplied)],
   [note earlier "Compute grant without the earlier credit basis reduction."],
   [money now x.grantReceivedThisYear],
   [note now "Exclude from gross income and AMTI."],
   [money now (Incentives.basisPart true x.grantReceivedThisYear)]]

def solarAndWindAwardRows (x : LegacyInvestment) : CreditRows :=
  let e := x.equipment
  let y := x.allocationProgramYear
  let eligible := assetLowIncome x
  let award := x.award
  let n := lowIncomeAmount48 x
  let rule := note x.solarOrWindOnlyFacility "Facility generates solely from qualifying wind or solar."
  benefitAndCapacityRows award x.project.service eligible rule x.awardFacilityWatts (investmentBasis48 x) ++
  [[money (eligible && windElection e) n],
   [money (eligible && solarOrSmallWind e) n],
   [money (eligible && x.associatedStorage && storageType e.kind) n],
   [note true "Establish §48(e) capacity allocation program within 180 days of enactment."],
   [countWhen award.allocationReceived.isSome award.allocatedWattsDC],
   [countWhen (y > 0) (if y == 2023 || y == 2024 then 1800000000 else 0)],
   [note true "Carry unused 2023 capacity into 2024, then transfer unused 2024 capacity to §48E(h)."]] ++
   capacityExpirationRows award x.project.service

def lateAssetRepair : LegacyInvestment :=
  let x := earlySolarInvestment ⟨2024,12,31⟩
  let project := {x.project with labor := {x.project.labor with repairInApplicablePeriod := [corrected 181]}}
  {x with project := project}

theorem repair_after_service :
    legacyInvestment lateAssetRepair = 51000 ∧ investmentRepairReview lateAssetRepair = true ∧
    let clean := cleanFacility .cleanInvestment 15
    let fixed := {clean with labor := {clean.labor with construction := []}}
    let failed := {fixed with labor := {fixed.labor with repairInApplicablePeriod := [corrected 181]}}
    cleanITC fixed = cleanITC failed ∧ cleanRepairReview failed = true := by decide +kernel

theorem fuel_cell_ceiling (x : LegacyInvestment) (n : Nat) (cell : x.equipment.kind = .fuelCell) :
    capacityLimited48 x n ≤ 3*x.project.nameplateWatts := by
  simp only [capacityLimited48,cell]
  exact Nat.min_le_right _ _

inductive PriorInvestmentIssue where
  | energyProperty (facts : LegacyInvestment)
  deriving Repr, ToJson, FromJson

def energyPropertyPlan : PriorInvestmentIssue → Plan CreditEffect
  | .energyProperty x =>
    ⟨"US:48",assetAmountRows x ++ assetIncreaseRows x ++ operatingEquipmentRows x ++
         storageAndNetworkRows x ++ energyCashGrantRows x ++ solarAndWindAwardRows x⟩
abbrev priorInvestmentRule := readPlan energyPropertyPlan
theorem priorInvestment_cases (k : String) (x : PriorInvestmentIssue) (v : Judgments CreditEffect) :
    resolve (priorInvestmentRule k) x = some v ↔ permits (priorInvestmentRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
