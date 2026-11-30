import TaxLaw.LegacyInvestmentElection

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw

def assetAmountRows (x : LegacyInvestment) : CreditRows :=
  let e := x.equipment
  let t := e.kind
  let b := x.basis
  let p := x.project
  let d := p.labor.began
  let k := assetDetailsKnown x
  let a := legacyInvestmentEligible x
  let base := legacyBaseRate e d
  let residual := t == .microturbine || ((sunPowerOrHeat t || t == .geothermal) && d.year ≥ 2025)
  let shares := fun (cond : Bool) => [rateWhen (a && cond) base]
  let asset := fun (cond : Bool) => [clause cond (!a) (CreditEffect.dollars (investmentBasis48 x))]
  let value := investmentBasis48 x
  let elected := t == .electedRenewable
  let offshore := offshoreElection e
  let wind := windElection e
  let windPhase := wind && !offshore && p.service.year < 2022
  let windCut := windDiscount p wind
  let heat := t == .heatPump
  let linked := energyInterconnection x
  let connected := a && linked > 0
  let post := newBondLaw p
  -- Basis, classification and financing.
  [[money k (legacyInvestment x), requireReview (!k || x.subjectTo49or50Restriction)
       "Confirm ownership, net eligible basis, commissioning, aggregated capacity, §§49–50 and conflicting claims."],
   [rateWhen a (equipmentPercent x)],
   shares (base == 600),
   shares (t == .fuelCell),
   shares ((sunPowerOrHeat t || t == .geothermal) && d.year < 2025),
   shares (lightOrGlass t),
   shares (t == .smallWind),shares (t == .wasteHeat),shares (storageType t),
   shares (t == .biogas),shares (t == .microgrid),shares (t == .combined || heat),
   [rateWhen (residual && k) base,note (residual && d.stamp < 20250616) "Apply pre-amendment 2% residual rate."],
   [money k b.rehabilitation47],
   [money (residual && d.stamp ≥ 20250616) 0,note (residual && d.stamp ≥ 20250616) "All increases barred."],
   [money a value],
   [note a "Qualifying energy property."],
   asset (sunPowerOrHeat t),asset (lightOrGlass t),asset (t == .geothermal),
   asset (t == .fuelCell || t == .microturbine),asset (t == .combined),asset (t == .smallWind),
   asset heat,asset (t == .wasteHeat),asset (storageType t),asset (t == .biogas),asset (t == .microgrid),
   [note b.constructed "Taxpayer construction, reconstruction or erection."],
   [note b.originalUseAcquisition "Original-use acquisition."],
   [note b.depreciable "Depreciable or amortizable."],
   [note x.meetsApplicableStandardsAtAcquisition "Performance and quality conditions."],
   [note x.meetsApplicableStandardsAtAcquisition "Treasury standards after consultation with Energy."],
   [note x.meetsApplicableStandardsAtAcquisition "Apply standards effective at acquisition."],
   [money (p.priorOrCurrent.contains .renewable) 0],
   [money (a && post) (investmentBeforeBonds48 x-reducedForBonds48 x),note (a && !post) "Pre-IRA construction."],
   -- Point election into §48 from §45.
   asset elected,
   [note (a && elected) "Treat qualified tangible property as energy property."],
   shares elected,
   [note (elected && e.irrevocable) "No §45 award for elected facility."],
   [money (a && elected) value],
   [note (elected && earlierSite p e.renewable && e.renewable.source != .irrigation) "Listed §45(d) facility."],
   [clause elected (p.service.year ≤ 2008 || d.year ≥ 2025) (.date d)],
   [note (elected && investmentAllowedByElection p && e.irrevocable) "Election conditions met."],
   [clause elected (p.priorOrCurrent.contains .renewable) (.instruction "No §45 credit allowed.")],
   [note (elected && e.irrevocable) "Irrevocable election."],
   [note (elected && eligibleEquipment b) "Qualified property."],
   [note (elected && (b.tangiblePersonal || b.integralOtherTangibleNonBuilding)) "Eligible tangible class."],
   [note (elected && b.tangiblePersonal) "Tangible personal property."],
   [note (elected && b.integralOtherTangibleNonBuilding) "Integral nonbuilding tangible property."],
   [note (elected && b.depreciable) "Depreciable or amortizable."],
   [note (elected && (b.constructed || b.originalUseAcquisition)) "Taxpayer construction or acquisition."],
   [note (elected && b.originalUseAcquisition) "Original use starts with the taxpayer."],
   [rateWhen windPhase (100*windCut)],
   [rateWhen (windPhase && d.year == 2017) 2000],
   [rateWhen (windPhase && d.year == 2018) 4000],
   [rateWhen (windPhase && d.year == 2019) 6000],
   [rateWhen (windPhase && (d.year == 2020 || d.year == 2021)) 4000],
   [rateWhen offshore 0],
   [note offshore "Wind in inland navigable or coastal waters of the United States."],
   [rateWhen (d.year > 2019 && p.service.year < 2022 && (t == .fuelCell || t == .smallWind ||
            sunPowerOrHeat t || lightOrGlass t)) 2600],
   [rateWhen (heat && k) (heatPumpBps d)],
   [rateWhen (heat && d.year < 2033 && p.service.year ≥ 2022) 600],
   [rateWhen (heat && d.year == 2033) 520],
   [rateWhen (heat && d.year == 2034) 440],
   -- Qualified utility interconnection.
   [money a linked],
   [money connected linked],
   [note connected "Required upgrade at or beyond the interconnection point."],
   [note connected "Cost borne by taxpayer."],
   [note connected "Taxpayer construction, reconstruction or erection qualifies."],
   [note connected "Payment or incurrence of construction cost also qualifies."],
   [note connected "A utility begins original use under the agreement."],
   [note connected "Agreement connects owned equipment to the utility system."],
   [note connected "Utility owns or operates the interconnected transmission or distribution system."],
   [money connected (Incentives.basisPart true (DRD.ratio linked value (legacyInvestment x)))]]

def assetIncreaseRows (x : LegacyInvestment) : CreditRows :=
  let p := x.project
  let e := x.equipment
  let a := legacyInvestmentEligible x
  let high := legacyPwa x
  let labor := p.labor
  let h := e.kind == .electedHydrogen
  let domestic := a && !h && legacyContent p (offshoreElection e)
  let community := a && !h && legacyCommunity p
  let bonus := pwaMultiplier high*200
  let hTier := legacyBaseRate e labor.began
  let selected := h && a
  let hRate := fun (n : Nat) => [rateWhen (selected && hTier == n) n]
  [[countWhen a (pwaMultiplier high)],
   [countWhen a p.netWatts,note a "Aggregate related property in one energy project."],
   [note (a && high) "Increased energy credit."],
   [countWhen (a && assetSmall x) p.netWatts],
   [clause (a && beforeGuidance labor) False (.date labor.began)],
   [note (a && constructionPwa labor) "Construction wage and apprentice conditions."],
   [note (a && labor.recordsRatesAllContractorsAndReliefConfirmed) "Include contractors and subcontractors."],
   [countWhen a labor.construction.length],
   [countWhen a labor.repairInApplicablePeriod.length,note a "Monitor five years of alteration and repair wages."],
   [note a "Apply local prevailing rates and deem future repair obligations met at initial service."],
   [money a ((labor.construction ++ labor.repairInApplicablePeriod).map workerDue).sum],
   [requireReview (investmentRepairReview x) "Check §50 schedule on loss of wage increase after applicable cures."],
   [note (a && apprenticeshipMet labor.began labor.training) "§45(b)(8) apprenticeship rules."],
   [rateWhen domestic bonus],
   [rateWhen domestic (domesticThreshold .oldInvestment labor.began (offshoreElection e))],
   [rateWhen domestic bonus],
   [rateWhen (domestic && !high) 200],[rateWhen (domestic && high) 1000],
   [rateWhen (a && p.products.directPay6417) (100*electivePct48 x)],
   [rateWhen community bonus],[rateWhen community bonus],
   [rateWhen (community && !high) 200],[rateWhen (community && high) 1000],
   -- Specific hydrogen investment election.
   [money selected (legacyInvestment x)],
   [money selected (investmentBasis48 x)],
   [rateWhen selected hTier],
   hRate 120,hRate 150,hRate 200,hRate 600,
   [note selected "Exclude §45V and §45Q for this facility and included carbon capture equipment."],
   [note (h && hydrogenInvestmentTest p e) "Specified clean hydrogen production facility."],
   [clause h (p.service.year ≤ 2022) (.date p.service)],
   [note selected "Election and credit coordination satisfied."],
   [clause h (e.prior45V || p.priorOrCurrent.contains .sequestration ||
      e.hydrogen.any (·.anyPriorOrCurrent45QOnEquipment)) (.instruction "No prior §45V or §45Q credit.")],
   [note (h && e.irrevocable) "Irrevocable election."],
   [countWhen selected ((e.hydrogen.map lifecycleRate).getD 0)],
   [note (h && e.hydrogen.any cleanOutput) "Qualified clean hydrogen under §45V(c)(2)."],
   [requireReview (h && !hydrogenInvestmentTest p e) "Check loss of expected emissions tier or missing verification and resulting recapture."],
   [note a "Apply Treasury guidance to project increases and elective payments."],
   [requireReview x.progressPaymentsOrPreOctober2008Basis "Determine historic basis periods, qualified progress expenditures and credits already claimed."]]

end TaxLaw.BusinessCreditsLaw
