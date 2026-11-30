import TaxLaw.CleanPlantElection

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw

def phaseAndSunsetRows (x : CleanPlant) : CreditRows :=
  let d := x.labor.began
  let b := d.valid
  let later := b && d.year > 2032
  let pct := fixedPhasePct d
  let wind := windEnergy x.technology
  let solar := x.technology == .solar
  [[note later "Multiply by the phase-out rate for that construction year."],
   [requireReview later "Determine that year's credit before applying phase-out."],
   [rateWhen later (100*pct)],
   [note later "Use the construction year."],
   [rateWhen (b && d.year == 2033) 10000],
   [rateWhen (b && d.year == 2034) 7500],
   [rateWhen (b && d.year == 2035) 5000],
   [rateWhen (b && d.year > 2035) 0],
   [note true "Post-amendment reference year is 2032. No phase reduction in 2025."],
   [money (b && x.service.valid && earlyTermination x.technology d x.service) 0],
   [note (wind || solar) "Special service cutoff for construction beginning after July 4, 2026."],
   [note wind "Wind electricity."],
   [note solar "Solar electricity."]]

def foreignElectricityRows (x : CleanPlant) : CreditRows :=
  let applies := x.yearBegins.valid && x.yearBegins.stamp > 20250704
  [[money (applies && pfeBarred x) 0],
   [money (applies && x.specifiedForeign) 0],
   [money (applies && x.foreignInfluencedExcludingEffectiveControl) 0],
   [money (applies && x.effectiveControlLinkedToThisFacility) 0]]

def outputContentRows (x : CleanPlant) : CreditRows :=
  let y := x.labor.began.year
  let d := x.products
  let offshore := x.technology == .offshoreWind
  let threshold := domesticThreshold .cleanOutput x.labor.began offshore
  let pass := domesticMet d threshold
  let pick := fun (b : Bool) (n : Nat) => [rateWhen b n]
  let elect := d.directPay6417
  let alternate := pass || x.netWatts < 1000000
  let scaled := elect && !alternate && !directPayRelief d
  let pct := directPayPct d pass x.netWatts x.labor.began
  [[rateWhen pass 1000,note pass "Compute domestic bonus independently of the energy community increase."],
   [note d.certification "Domestic content certified on completion."],
   [note d.usSteelAndIron "US production under federal steel and iron rules."],
   [money (domesticShareMet d threshold) d.domesticManufacturedCost],
   [rateWhen (!offshore) threshold],
   pick (!offshore && y < 2025) 4000,
   pick (!offshore && y == 2025) 4500,
   pick (!offshore && y == 2026) 5000,
   pick (!offshore && y > 2026) 5500,
   [rateWhen offshore threshold],
   pick (offshore && y < 2025) 2000,
   pick (offshore && y == 2025) 2750,
   pick (offshore && y == 2026) 3500,
   pick (offshore && y == 2027) 4500,
   pick (offshore && y > 2027) 5500,
   [money (elect && outputEligible x) (cleanPTC x)],
   [money (elect && outputEligible x) (fundedCredit x.funding (Production.creditOutput (plantGenerator x)))],
   pick elect (100*pct),
   [note (elect && alternate) "Full elective-payment rate."],
   [note (elect && pass) "Domestic-content condition met."],
   [note (elect && x.netWatts < 1000000) "Below one megawatt AC."],
   pick (elect && alternate) 10000,
   [note scaled "Apply construction-year schedule."],
   pick (scaled && y < 2024) 10000,
   pick (scaled && y == 2024) 9000,
   pick (scaled && y == 2025) 8500,
   pick (scaled && y > 2025) 0,
   [note (elect && directPayRelief d) "Treasury domestic-content exception."],
   [rateWhen (elect && d.increaseInOverallCostBps > 2500) d.increaseInOverallCostBps],
   [note (elect && d.insufficientQuantityOrQuality) "US product lacks sufficient quality, quantity or availability."],
   pick (elect && directPayRelief d) 10000]

def cleanOutputRows (x : CleanPlant) : CreditRows :=
  let p := plantGenerator x
  let k := plantKnown x
  let a := outputEligible x
  let amount := cleanPTC x
  let high := Production.alternative p
  let e := x.emissions
  let v := x.evidence
  let ac := v != .original && v != .unsupported
  let cap := fun (method : CapacityEvidence) => [note (v == method) "Capacity addition substantiated."]
  let carbon := carbonExcludable e
  let heat := x.chpQualified
  let raw := Production.creditOutput p
  [[money k amount,requireReview (!k) "Confirm dates, incremental eligible quantities, ownership and actual emissions rate.",
    requireReview (!x.labor.recordsRatesAllContractorsAndReliefConfirmed && !high) "Check labor eligibility before using a higher rate."],
   [countWhen a (p.soldUnrelatedKwh+p.usedOrStoredSeparatelyMeteredKwh)],
   [note a "Taxpayer production at a qualified facility."],
   [countWhen a x.soldUnrelatedKwh],
   [countWhen (a && x.independentMeter) x.otherMeteredKwh],
   [fractional a (6*Production.multiplied p) 1000],
   [fractional (a && !high) 6 1000],
   [note (a && high) "Alternative amount."],
   [note (x.netWatts < 1000000) "AC output below one megawatt."],
   [note (beforeGuidance x.labor) "Began before January 29, 2023."],
   [note (fullPwa x.labor) "Both labor conditions met."],
   [note (x.labor.construction.all wageMet && repairMet x.labor) "Construction and repair wages."],
   [note (apprenticeshipMet p.began x.labor.training) "Construction apprenticeship."],
   [fractional (a && high) 30 1000],
   [note a "Eligible facility."],
   [note (x.technology != .storage) "Electric generation."],
   [clause k (x.service.year < 2025) (.date x.service)],
   [note (e.actualMilligramsPerKwh.any (· ≤ 0)) "Actual emissions rate nonpositive."],
   [clause a False (.date (ISO.afterMonths x.service 120)),note a "First day outside the ten-year period."],
   [note ac "Pre-2025 site limited to incremental production."],
   [note (v == .newUnit) "New post-2024 unit."],
   [note (ac && v != .newUnit) "Post-2024 capacity addition."],
   [note (ac && v != .newUnit) "Use a permitted determination or report."],
   cap .ferc, cap .independent, cap .transmissionOperator, cap .treasury,
   [money (incompatibleCredit x) 0],
   [money (materialBarred x) 0],
   [note (emissionsKnown e) "Amount of greenhouse gas emitted per unit of electricity."],
   [note (e.combustionOrGasification && e.lifecycleModelApproved) "Use net lifecycle emissions."],
   [note (emissionsKnown e && !e.provisional) "Use published annual emissions table."],
   [note e.provisional "Petition for a provisional rate where no assigned rate exists."],
   [note (x.yearBegins.stamp > 20250704) "Treasury considers existing accepted net lifecycle studies."],
   [note carbon "Qualified captured CO2 excluded."],
   [note (carbon && e.secureDisposal) "Secure disposal under §45Q(f)(2)."],
   [note (carbon && e.qualifiedUtilization) "Use under §45Q(f)(5)."],
   [fractional k 6 1000,fractional k 30 1000],
   [note true "Annual publication by April 1."],
   [note true "2025 indexed factor 1.9971, rounded to the nearest 0.05 cent."]] ++
   phaseAndSunsetRows x ++
  [[note k "Use federal emissions definitions."],
   [note k "CO2 equivalents per kWh."],
   [note k "Clean Air Act greenhouse gases."],
   [note carbon "Qualifying industrial carbon dioxide."],
   [note e.otherwiseReleased "Industrial emission otherwise released."],
   [note e.measuredAndVerified "Measured at capture and verified at disposal or use."],
   [note e.capturedAndDisposedDomestically "Capture and disposition within US or possession."],
   [note k "Apply Treasury implementing guidance."],
   [note (x.us || x.possession) "Domestic production restriction."],
   [note x.us "United States under §638(1)."],
   [note x.possession "Possession under §638(2)."],
   [note heat "Combined heat and power adjustment."],
   [countWhen heat (heatKwh x)],
   [note heat "Include emissions attributable to thermal production."],
   [note heat "Apply modified §48(c)(3) system definition."],
   [countWhen heat (heatKwh x)],
   [countWhen heat x.usefulThermalBtu],
   [countWhen heat x.heatRateBtuPerKwh],
   [note heat "Heat rate is energy used per unit of electricity produced."],
   [note k "Allocate production by ownership shares of gross sales."],
   [note k "Apply §52(b) related-person and consolidated group resale tests."],
   [note k "Apply special taxpayer allocation rules."]] ++
   cooperativeUse x.patrons amount ++
  [[rateWhen (a && p.energyRegion) 1000],
   [money a (raw-fundedCredit x.funding raw)],
   [note (repairMet x.labor) "Apply §45(b)(7) prevailing wages and cure."],
   [note (apprenticeshipMet p.began x.labor.training) "Apply §45(b)(8)."]] ++
   outputContentRows x ++ foreignElectricityRows x ++
  [[money (leasedBarred x) 0]]

end TaxLaw.BusinessCreditsLaw
