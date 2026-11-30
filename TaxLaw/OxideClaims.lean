import TaxLaw.CaptureWindowAndRate

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

def oxideRateRows (x : CaptureClaim) : CreditRows :=
  let known := captureKnown x
  let a := qualifyingCapture x
  let price := centsPerTon x
  let q := usedTons x
  let installed := x.facilityService.year < 2023 && x.equipmentService.year > 2022
  let split := additionalTons x
  let old := (effectiveService x).stamp < 20180209
  let air := captureType x == .air
  let used := fun (b : Bool) => [countWhen (a && b) q]
  let amount := fun (b : Bool) => [clause (a && b) False (CreditEffect.cents price)]
  let legacy := fun (s : String) => [clause old True (CreditEffect.instruction s)]
  [[money known (calendarCapture x),
    requireReview (!known) "Verify period lots, train allocation, baseline, use, lifecycle proof and elections."],
   legacy "Historical $20 storage category.",legacy "Equipment placed before February 9, 2018.",
   legacy "Secure disposal without recovery or utilization.",
   legacy "Historical $10 recovery or utilization category.",legacy "Pre-February 9, 2018 equipment.",
   legacy "Enhanced recovery and secure storage.",legacy "Section 45Q(f)(5) utilization.",
   amount true,
   [clause a False (.date (captureStart x)),note a "Twelve-year equipment period."],
   used (x.use == .storage),used (x.use == .recovery),used (utilityUse x),
   amount (!x.electPriorRates),
   [clause (a && !x.electPriorRates) False (.cents price),
    note a "Apply pre-2023 interpolation or modern rate. Equal disposition rates start with service after July 4, 2025."],
   [note (x.yearBegan.year > 2026) "Apply published annual inflation factor."],
   amount (air && x.facilityService.year > 2022 && !x.electPriorRates),
   amount (air && installed && !x.electPriorRates),
   [note installed "Facility placed before January 1, 2023."],
   [clause installed False (.date x.equipmentService)],
   [note a "Applicable amount rounded to cents."],
   [note split "Split old and added capture capacity."],
   [countWhen split (min x.annualCaptured x.capacityBefore2018)],
   [countWhen split x.annualCaptured],
   [countWhen split x.capacityBefore2018],
   [countWhen split (eligiblePeriodTons x)],
   [countWhen split x.annualCaptured],
   [countWhen split x.capacityBefore2018],
   amount x.electPriorRates]

def oxideFacilityRows (x : CaptureClaim) : CreditRows :=
  let d := x.equipmentLabor.began
  let modern := modernThreshold x
  let site := validCaptureSite x
  let total := x.annualCaptured
  let air := captureType x == .air
  let g := captureGenerator x
  let power := g.isSome
  let newPlant := (effectiveService x).stamp ≥ 20180209
  let old := !air && !newPlant
  let industry := !air && newPlant
  let age := (g.map (fun p => baselineAge p d)).getD 0
  let b := (g.map (fun p => powerBaseline p d)).getD (0,1)
  let verified := fun (applies : Bool) =>
    [note (applies && x.verifiedAtBothEnds) "Measured at source and verified at disposition or use."]
  let release := fun (applies : Bool) =>
    [note (applies && x.otherwiseReleasedOrAmbientCo2) "Otherwise released as industrial emission."]
  [[note true "Apply eligible gas and measurement definitions."],
   [countWhen (qualifyingCapture x) (usedTons x)],
   [note old "Pre-2018 industrial CO2."],
   [clause old False (.date (effectiveService x))],
   release old,verified old,
   [note industry "CO2 or another carbon oxide."],
   [clause industry False (.date (effectiveService x))],
   release industry,verified industry,
   [note air "Direct air capture of CO2."],
   [note (air && x.otherwiseReleasedOrAmbientCo2) "Captured from ambient air."],
   verified air,
   [countWhen (x.use == .recovery) x.ownInitialTonsInPeriod,note true "Exclude recycled reinjections."],
   [note (site && tonRequirement x) "Industrial or direct air facility."],
   [clause site False (.date x.facilityLabor.began)],
   [clause (d.valid && d.year < 2033) False (.date d)],
   [note x.plannedEquipmentOriginally "Original design included capture equipment."],
   [note (tonRequirement x) "Annual capture requirement met.",note (!modern) "Use pre-IRA capture thresholds."],
   [countWhen (modern && air && total ≥ 1000) total],
   [note (modern && power && tonRequirement x) "Electricity generation and design tests met."],
   [countWhen (modern && power && total ≥ 18750) total],
   [rateWhen (modern && g.any (fun p => designCapturesEnough p d)) 7500],
   [countWhen (modern && !power && !air && total ≥ 12500) total],
   [note power "Identify generating unit and baseline."],
   [note power "Principal electric generating unit for the capture equipment."],
   [countWhen power b.1,countWhen power b.2,note power "Annual baseline mass numerator and denominator."],
   [note (power && age > 0) "Use average annual production."],
   [note (power && age == 1) "Average from service to equipment construction."],
   [note (power && age == 2) "Average highest three annual amounts in preceding twelve years."],
   [note (power && age == 0) "New or not-yet-placed generating unit."],
   [note (g.any (fun p => d.stamp < p.unitService.stamp)) "Construction before unit service."],
   [note (g.any (fun p => age == 0 && p.unitService.stamp ≤ d.stamp)) "Within first year of service."],
   [rateWhen (power && age == 0) 6000],
   [note power "Capacity factor compares actual output with continuous full-power output."],
   [note (air && site) "Direct air capture."],
   [note (air && !site) "Check statutory exclusions."],
   [money (air && x.deliberateSubsurfaceRelease) 0],
   [money (air && x.naturalPhotosynthesis) 0],
   [note x.qualifiedRecovery "Modified §43(c)(2) oil or gas recovery project."],
   [note (x.use == .recovery) "Section 193(b)(2) tertiary injectant."]]

def oxideDispositionRows (x : CaptureClaim) : CreditRows :=
  let a := qualifyingCapture x
  let u := utilityUse x
  let n := calendarCapture x
  let assigned := a && x.assignedToDisposer
  let elected := electDeemed2018 x
  let old := (effectiveService x).stamp < 20180209
  let later := x.yearBegan.stamp > 20250704
  [[note (x.domesticUS || x.possession) "Qualifying capture and disposition locations."],
   [note x.domesticUS "US."],[note x.possession "US possession."],
   [note x.disposedSecurely "Secure geological storage under agency regulations."],
   [money (a && !assigned) n],
   [note old "Former capturer who ensured disposition."],
   [note (a && x.ownerEnsuredCaptureAndDisposition) "Equipment owner physically or contractually ensures capture and disposition."],
   [note assigned "Section 45Q(f)(3)(B) election."],
   [money assigned n,note assigned "Disposer, user or utilizer claims assigned amount."],
   [money assigned 0,note assigned "Owner cannot claim the assigned amount."],
   [money x.recapture.isSome (x.recapture.getD 0),requireReview x.recapture.isNone "Review storage failures, net leakage and prior claim recapture."],
   [countWhen (a && u) (usedTons x)],
   [note (x.use == .fixation) "Qualifying fixation."],
   [note (x.use == .conversion) "Chemical conversion to securely stored material."],
   [note (x.use == .approvedMarket) "Commercial purpose approved by Treasury."],
   [countWhen (a && u) (x.lifecycleIsolatedOrDisplaced.getD 0)],
   [note (a && u) "Count proven permanent isolation."],
   [note (a && u) "Or proven displaced emissions."],
   [note (a && u) "Count only qualifying utilization."],
   [note u "Clean Air Act lifecycle accounting."],
   [clause elected False (.date (effectiveService x))],
   [note elected "Applicable facility with at least 500,000 annual metric tons."],
   [clause (x.facilityService.stamp < 20180209) False (.date x.facilityService)],
   [note x.elect2018ForPreviouslyUnclaimedFacility "No claim for a tax year ending before February 9, 2018."],
   [note x.electPriorRates "Index elective prior amounts."],
   [clause x.electPriorRates False (.cents (if x.use == .storage then 2843 else 1421))],
   [note x.electPriorRates "Section 43 adjustment with 2008 base."],
   [money a (DRD.ratio (centsPerTon x) 100 (usedTons x)-n)],
   [clause (disasterReset x) False (.date (captureStart x))],
   [note x.noEarlierEquipmentClaim "No prior taxpayer claimed the equipment credit."],
   [note x.disasterAndCessationAfterService "Federally declared disaster in facility area after service."],
   [note x.disasterAndCessationAfterService "Disaster caused cessation of equipment or plant."],
   [money (blockedCapture x) 0],
   [money (later && x.specifiedForeign) 0],
   [money (later && x.influencedExcludingContractControl) 0],
   [money old 0,note old "Historical program ended by 2023 or earlier aggregate 75 million tons cutoff."],
   [note old "Count pre-2018 statute credits for aggregate threshold."],
   [note old "Include subsequent §45Q(a)(1)-(2) tonnage."]]

def oxideLaborRows (x : CaptureClaim) : CreditRows :=
  let f := x.facilityLabor
  let e := x.equipmentLabor
  let modern := (effectiveService x).year > 2022
  let both := modern && !beforeGuidance f
  let newer := modern && beforeGuidance f && !beforeGuidance e
  let bonus := wageMultiplierQ x
  let wage := fun (p : LaborCompliance) => p.construction.all wageMet && repairMet p
  let training := fun (p : LaborCompliance) => apprenticeshipMet p.began p.training
  [[countWhen (qualifyingCapture x && bonus) 5],
   [note bonus "Qualifying facility or equipment."],
   [note both "Facility and equipment both subject to labor tests."],
   [note (both && wage f && wage e) "Facility and equipment wages."],
   [note (both && training f && training e) "Facility and equipment apprenticeships."],
   [note newer "New equipment at grandfathered facility."],
   [note (newer && wage e) "Equipment wages."],
   [note (newer && training e) "Equipment apprenticeships."],
   [note (modern && beforeGuidance f && beforeGuidance e) "Both began before January 29, 2023."],
   [note (both || newer) "Include laborers and mechanics of contractors and subcontractors."],
   [note bonus "Apply relevant construction wage test."],
   [note bonus "Test qualifying repairs and alterations in the twelve-year period."],
   [note bonus "Most recent applicable Labor Department prevailing wages."],
   [note (both || newer) "Apply §45(b)(7)(B) corrections."],
   [note (both || newer) "Apply §45(b)(8)."],
   [note bonus "Verify and document increased amount."],
   [note true "Treasury implementation rules."],
   [note (additionalTons x) "Check transitional capture allocations."],
   [note (validCaptureSite x) "Apply facility construction guidance."],
   [note ((captureGenerator x).any (fun p => p.approvedAdjustedBaseline.isSome)) "Use Treasury-approved adjusted generating baseline."]]

inductive OxideQuestion where
  | oxideCaptured (facts : CaptureClaim)
  deriving Repr, ToJson, FromJson
def oxidePlan : OxideQuestion → Plan CreditEffect
  | .oxideCaptured x => ⟨"US:45Q",oxideRateRows x ++ oxideFacilityRows x ++
      oxideDispositionRows x ++ oxideLaborRows x⟩
abbrev oxideClaimRule := readPlan oxidePlan
theorem oxideClaim_cases (k : String) (x : OxideQuestion) (v : Judgments CreditEffect) :
    resolve (oxideClaimRule k) x = some v ↔ permits (oxideClaimRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
