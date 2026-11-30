import TaxLaw.CoalAsPriorProduction

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw

def workerFailures (p : LaborCompliance) :=
  (p.construction ++ p.repairInApplicablePeriod).filter (·.wageShortfall > 0)

/-- Rows §45(b)(6)–(8). Corrected failures and uncorrected failures
    both contribute to the computed amounts originally due. -/
def renewableLaborRows (x : RenewableClaim) : CreditRows :=
  let q := x.project
  let p := q.labor
  let b := p.began
  let w := workerFailures p
  let t := p.training
  let on := earlierOutputEligible x && q.service.year ≥ 2022
  let inc := on && projectIncreased q
  let useLabor := on && q.netWatts ≥ 1000000 && !beforeGuidance p
  let violated := useLabor && !w.isEmpty
  let intentional := w.filter (·.intentionalDisregard)
  let missed := useLabor && !(qualifiedHours b t && participation t)
  let fees := missed && !goodFaithException t && !(t.penaltyReliefApplies && !t.intentionalDisregard)
  [[countWhen on (outputMultiplier q)],
   [note inc "At least one route to the increased credit."],
   [countWhen (on && q.netWatts < 1000000) q.netWatts],
   [clause (on && beforeGuidance p) False (.date b)],
   [note (on && fullPwa p) "Prevailing wage and apprenticeship satisfied."],
   [requireReview (useLabor && !p.recordsRatesAllContractorsAndReliefConfirmed)
      "Check payroll, classification, contractors, posted rates, applicable relief and apprenticeship records."],
   [countWhen useLabor p.construction.length],
   [countWhen useLabor p.repairInApplicablePeriod.length],
   [note (useLabor && p.construction.all wageMet && repairMet p) "Applicable local prevailing wages or proper cure."],
   [clause violated (!w.all wageMet) (.instruction "Cured prevailing-wage failure.")],
   [money violated (w.map workerDue).sum],
   [money violated (w.map WorkerCorrection.wageShortfall).sum],
   [note violated "Subtract wages paid for the underpaid period."],
   [note violated "Compute wages required at the applicable rate for that same period."],
   [money violated (w.map WorkerCorrection.interestAtSpecialRate).sum,note violated "Use §6621 with six percentage points."],
   [money violated (w.map workerPenalty).sum],
   [money (violated && w.any (fun v => !v.intentionalDisregard && !v.penaltyReliefApplies)) 5000],
   [countWhen violated w.length],
   [note violated "Deficiency procedures under chapter 63 do not apply to this penalty."],
   [countWhen violated intentional.length],
   [money (violated && !intentional.isEmpty) (intentional.map workerDue).sum],
   [money (violated && !intentional.isEmpty) (10000*intentional.length)],
   [clause violated (w.any (fun f => f.daysAfterFinalDetermination.any (· > 180)))
      (.instruction "Complete corrections and penalty payments within 180 days of a final determination.")],
   -- Construction apprentices.
   [note (useLabor && apprenticeshipMet b t) "Apprenticeship satisfied or failure excused."],
   [countWhen useLabor t.qualifiedHoursAfterRatios],
   [rateWhen on (apprenticeRate b)],
   [rateWhen (on && b.year < 2023) 1000],
   [rateWhen (on && b.year == 2023) 1250],
   [rateWhen (on && b.year > 2023) 1500],
   [note useLabor "Count qualified hours after applying local apprentice-to-journeyworker ratios."],
   [clause useLabor (!participation t) (.instruction "Each employer of at least four employs an apprentice.")],
   [clause missed (!apprenticeshipMet b t) (.instruction "Good faith or penalty cures the failure.")],
   [note (missed && goodFaithException t) "Covered good-faith request."],
   [money fees (apprenticePenalty t)],
   [money (fees && !t.intentionalDisregard) 50],
   [countWhen fees t.unexcusedFailedHours],
   [note (missed && t.validRequestCoversShortfall) "Request to a registered apprenticeship program."],
   [clause (missed && t.denied) t.refusedToComply (.instruction "Denial despite complying with program terms.")],
   [countWhen (missed && t.unansweredBusinessDays ≥ 5) t.unansweredBusinessDays],
   [money (fees && t.intentionalDisregard) 500],
   [note useLabor "Apply statutory hour and apprentice definitions."],
   [countWhen useLabor t.nonexcludedHours],
   [note useLabor "Include covered construction, alteration and repair hours."],
   [note useLabor "Exclude hours of specified positions."],
   [note useLabor "Exclude foremen."],
   [note useLabor "Exclude superintendents."],
   [note useLabor "Exclude owners."],
   [note useLabor "Exclude bona fide executive, administrative and professional staff."],
   [note useLabor "Count employees participating in a registered apprenticeship program."]]

def renewableBonusRows (x : RenewableClaim) : CreditRows :=
  let p := x.project
  let a := earlierOutputEligible x && p.service.year ≥ 2023
  let offshore := x.site.source == .offshoreWind
  let d := p.products
  let pass := legacyContent p offshore
  let elect := a && d.directPay6417
  let exempt := pass || p.netWatts < 1000000
  let adjusted := elect && !exempt && !directPayRelief d
  let s := p.area
  let later := fun (text : String) => [clause True True (CreditEffect.instruction text)]
  [[rateWhen (a && pass) 1000],
   [clause (a && d.certification) (!pass) (.instruction "Domestic content certification for completed facility.")],
   [note (a && d.usSteelAndIron) "Domestic iron and steel under 49 CFR 661.5."],
   [money (a && pass) d.domesticManufacturedCost,money a d.totalManufacturedCost],
   [rateWhen (a && !offshore) 4000],
   [rateWhen (a && offshore) 2000],
   [money elect (legacyOutput x)],
   [note elect "Apply elective payment percentage to otherwise determined amount."],
   [rateWhen elect (100*oldDirectPct p offshore)],
   [note (elect && exempt) "Exempt project."],
   [note (elect && pass) "Domestic content satisfied."],
   [countWhen (elect && p.netWatts < 1000000) p.netWatts],
   [rateWhen (elect && exempt) 10000],
   [rateWhen adjusted (100*oldDirectPct p offshore)],
   [rateWhen (adjusted && p.labor.began.year < 2024) 10000],
   [rateWhen (adjusted && p.labor.began.year == 2024) 9000],
   [note (elect && directPayRelief d) "Secretary grants exception."],
   [rateWhen (elect && d.increaseInOverallCostBps > 2500) d.increaseInOverallCostBps],
   [note (elect && d.insufficientQuantityOrQuality) "Domestic supply or quality insufficient."],
   [rateWhen (elect && directPayRelief d) 10000],
   [rateWhen (a && legacyCommunity p) 1000],
   [note (a && legacyCommunity p) "Energy community."],
   [note (a && s.brownfield) "Eligible brownfield site."],
   [note (a && decliningFossilArea s) "Qualifying statistical area."],
   [rateWhen (a && s.fossilJobsSince2010Bps ≥ 17) s.fossilJobsSince2010Bps,
    rateWhen (a && s.fossilLocalTaxSince2010Bps ≥ 2500) s.fossilLocalTaxSince2010Bps],
   [note (a && s.unemploymentAtLeastPreviousNational) "At least the prior national unemployment rate."],
   [note (a && (retiredCoalArea s || s.adjoinsQualifyingCoalTract)) "Coal community tract."],
   [note (a && retiredCoalArea s) "Affected tract."],
   [countWhen (a && s.coalMineClosureYear ≥ 2000) s.coalMineClosureYear],
   [countWhen (a && s.coalGeneratorRetirementYear ≥ 2010) s.coalGeneratorRetirementYear],
   [note (a && s.adjoinsQualifyingCoalTract) "Adjoins an affected tract."],
   -- P.L. 119-21 §70512(l)(1). No post-enactment tax year here.
   later "Advanced nuclear metropolitan employment test applies only in later tax years.",
   later "Advanced nuclear facility employment.",
   later "Nuclear research and development.",
   later "Nuclear fuel cycle.",
   later "Nuclear component manufacturing or assembly.",
   later "Approved design under §45J.",
   later "Alternative site-specific authorization or combined license.",
   [note a "Treasury guidance governs increased amounts, payment reductions and exceptions."]]

end TaxLaw.BusinessCreditsLaw
