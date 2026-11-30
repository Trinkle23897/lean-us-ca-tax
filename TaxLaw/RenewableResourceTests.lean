import TaxLaw.PrevailingProjectWage

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw

def powerResourceRows (x : RenewableClaim) : CreditRows :=
  let p := x.project
  let q := x.site
  let r := q.source
  let b := resourceKnown q
  let c := x.coal
  let irrigation := r == .irrigation
  let closed := r == .closed || r == .modifiedClosed
  let openLoop := openBiomass r
  let animal := r == .animal
  let refined := r == .refinedCoal
  let steel := r == .steelFuel
  let indian := r == .indianCoal
  let expansion := r == .hydroExpansion
  let dam := r == .newHydro
  let marine := hydrokinetic r
  let pipe := r == .pipeline
  let classifier := fun (field : Bool) (description : String) => [note (b && field) description]
  [[note b "Apply eligible fuel, power and resource tests."],
   [countWhen (earlierSite p q) (saleEquivalent x)],
   classifier (windSite x) "Wind.",
   classifier closed "Closed-loop biomass.",
   classifier openLoop "Open-loop biomass.",
   classifier (r == .geothermal) "Geothermal deposit.",
   classifier (r == .solar) "Solar.",
   classifier irrigation "Small irrigation power.",
   classifier (municipal r) "Municipal solid waste.",
   classifier (hydropower r) "Qualified hydropower.",
   classifier marine "Marine or hydrokinetic.",
   classifier closed "Plant material grown exclusively for electricity production.",
   [clause (b && openLoop) q.fossilCofireBeyondStartup (.instruction "Qualifying open-loop material.")],
   classifier animal "Livestock waste nutrients.",
   classifier (openLoop && !animal) "Eligible lignin or nonhazardous solid cellulosic waste.",
   classifier (r == .forestry) "Residues, thinnings, slash or brush.",
   classifier (r == .woodWaste) "Eligible wood excludes treated or painted wood, municipal waste, gas and recyclable paper.",
   classifier (r == .farming) "Agricultural byproducts or residues.",
   [note (closed || q.fossilCofireBeyondStartup) "Open-loop classification excluded."],
   classifier animal "Manure or litter including bedding.",
   classifier animal "Includes bovine, swine, poultry and sheep.",
   classifier (r == .geothermal) "§613(e)(2) geothermal deposit.",
   classifier irrigation "Irrigation system.",
   [clause irrigation q.marineOrIrrigationStructureDisqualifies (.instruction "Canal or ditch without a dam or impoundment.")],
   [countWhen (irrigation && 150000 ≤ p.nameplateWatts && p.nameplateWatts < 5000000) p.nameplateWatts],
   [clause (b && municipal r) q.segregatedRecyclablePaper (.instruction "Statutory solid waste.")],
   -- Historical coal categories.
   [note (refined || steel) "Eligible refined coal includes qualifying steel industry fuel."],
   [note (refined && coalRule x) "Ordinary refined coal."],
   classifier refined "Coal, lignite or high-carbon fly ash fuel, including feedstock.",
   classifier (refined && c.expectedSteam) "Steam production reasonably expected.",
   classifier (refined && reducedCoalEmissions x) "Certified reduction without dilution.",
   classifier steel "Steel industry fuel.",
   [rateWhen (refined && reducedCoalEmissions x) c.reducedNitrogenBps,
    rateWhen (refined && reducedCoalEmissions x) (max c.reducedSulfurBps c.reducedMercuryBps)],
   classifier (steel && c.wasteSludgeProcessForCoke) "Qualifying steel fuel.",
   classifier (steel && c.wasteSludgeProcessForCoke) "Coal waste sludge applied to coal.",
   classifier (steel && c.wasteSludgeProcessForCoke) "Feedstock used for coke.",
   classifier steel "Sludge and related byproducts of metallurgical coke production.",
   -- Hydropower expansion, conversion and Indian coal.
   [countWhen (earlierSite p q && hydropower r) (saleEquivalent x)],
   classifier (expansion && q.damPlaced.any (·.stamp ≤ 20050808)) "Existing hydroelectric dam.",
   classifier (dam && renewableFacility p q) "Conversion of a qualifying dam.",
   [rateWhen (b && expansion) (generationBps x),note (b && expansion) "FERC-certified baseline and same flow data."],
   classifier expansion "Exclude operational changes unrelated to additions or improvements.",
   classifier (dam && renewableFacility p q) "Eligible conversion.",
   classifier (dam && q.fercLicenseAndEnvironmentMet) "Licensed by FERC with applicable approvals.",
   classifier (dam && q.formerDamWithoutElectricityAtEnactment) "Former flood, navigation or water-supply dam.",
   classifier (dam && q.appropriateWaterLevel) "Maintain water surface subject to environmental license conditions.",
   classifier (dam && q.appropriateWaterLevel) "Treasury certifies in consultation with FERC.",
   classifier (indian && (c.tribalReservesJune2005 || c.trustReservesJune2005)) "Reserves on June 14, 2005.",
   classifier (indian && c.tribalReservesJune2005) "Tribe owned.",
   classifier (indian && c.trustReservesJune2005) "Federal trust for tribe or members.",
   classifier indian "§7871(c)(3)(E)(ii) tribal classification.",
   classifier marine "Listed water resource.",
   classifier (r == .waves) "Waves, tides or ocean currents.",
   classifier (r == .rivers) "Free-flowing river, lake or stream.",
   classifier (r == .channels) "Man-made channel including authorized nonmechanical flow acceleration.",
   classifier (r == .thermalGradient) "Ocean temperature differential.",
   classifier (pipe && p.service.year > 2022) "Eligible pressurized water after 2022.",
   classifier (pipe && q.distributionRatherThanElectricity) "Agricultural, municipal or industrial distribution.",
   classifier (pipe && q.distributionRatherThanElectricity) "Primary purpose is water supply.",
   [clause marine q.marineOrIrrigationStructureDisqualifies (.instruction "No prohibited dam, diversion or impoundment.") ]]

def renewableSiteRows (x : RenewableClaim) : CreditRows :=
  let p := x.project
  let q := x.site
  let r := q.source
  let ok := earlierSite p q
  let openLoop := openBiomass r
  let animal := r == .animal
  let modified := r == .modifiedClosed
  let operator := !q.taxpayerOwner && q.producingLesseeOrOperator
  let expansion := r == .hydroExpansion
  let placed := fun (applies : Bool) => [clause applies (!ok) (CreditEffect.date p.service)]
  [[note ok "Qualified renewable facility."],
   placed (windSite x),
   placed (r == .closed || modified),
   placed (r == .closed),
   placed modified,
   [clause modified (!ok) (.date (q.modificationBegan.getD p.service))],
   [countWhen (ok && r == .closed && q.newUnitAt.isSome) (saleEquivalent x)],
   [note (ok && modified) "Special co-firing rules."],
   [clause (ok && modified) False (.date (legacyClock p r))],
   [note (ok && modified && operator) "Credit belongs to producing lessee or operator."],
   placed openLoop,placed animal,
   [clause animal (!ok) (.date p.labor.began)],
   [countWhen (animal && p.nameplateWatts ≥ 150000) p.nameplateWatts],
   [clause (openLoop && !animal) (!ok) (.date p.labor.began)],
   [countWhen (ok && openLoop && q.newUnitAt.isSome) (saleEquivalent x)],
   [note (ok && openLoop && operator) "Credit belongs to producing lessee or operator."],
   [clause (r == .solar || r == .geothermal) (!ok || p.priorOrCurrent.contains .energy) (.date p.service)],
   placed (r == .irrigation),placed (r == .landfillGas),placed (r == .trash),
   [note (r == .refinedCoal || r == .steelFuel) "Apply original coal plant or steel-fuel modification dates."],
   [clause (r == .steelFuel) (p.service.year ≥ 2010) (.date p.service)],
   [clause (r == .refinedCoal) (p.service.stamp ≤ 20041022 || p.service.year ≥ 2012) (.date p.service)],
   placed (hydropower r),
   [countWhen (ok && expansion) (saleEquivalent x)],
   placed (r == .newHydro),
   [clause (ok && hydropower r) False (.date (legacyClock p r))],
   [clause expansion (p.labor.began.year ≥ 2025) (.date p.labor.began)],
   [countWhen (r == .indianCoal) x.coal.tons],
   placed (hydrokinetic r),
   [countWhen (hydrokinetic r) (if p.service.year > 2022 then 25000 else 150000)],
   [clause (hydrokinetic r) (!ok) (.date p.labor.began)]]

end TaxLaw.BusinessCreditsLaw
