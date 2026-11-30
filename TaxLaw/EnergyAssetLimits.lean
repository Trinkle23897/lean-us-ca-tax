import TaxLaw.OlderAssetPercentage

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw

def operatingEquipmentRows (x : LegacyInvestment) : CreditRows :=
  let p := x.project
  let e := x.equipment
  let t := e.kind
  let w := p.nameplateWatts
  let a := legacyInvestmentEligible x
  let d := p.labor.began
  let cell := t == .fuelCell
  let turbine := t == .microturbine
  let chp := t == .combined
  let small := t == .smallWind
  let waste := t == .wasteHeat
  let b := e.combined
  let heat := usefulEnergy b
  let biomass := chp && biomassSystem b
  let deadline := fun (cond : Bool) => [clause cond (d.year ≥ 2025) (CreditEffect.date d)]
  [[note a "Energy equipment classification."],
   [money (a && cell) (investmentBeforeBonds48 x)],
   [countWhen (cell && w ≥ (if e.linearGenerator then 1000 else 500)) w],
   [rateWhen (cell && e.efficiencyBps > 3000) e.efficiencyBps],
   [money (a && cell) (3*w)],
   [note (cell && e.conformsToTechnicalDefinition) "Integrated electrochemical or electromechanical system."],
   [clause (cell && e.linearGenerator) e.rotating (.instruction "Linear assembly has no rotating parts.")],
   deadline cell,
   [money (a && turbine) (investmentBeforeBonds48 x)],
   [countWhen (turbine && w < 2000000) w],
   [rateWhen (turbine && e.efficiencyBps ≥ 2600) e.efficiencyBps],
   [money (a && turbine) (DRD.ratio 1 5 w)],
   [note (turbine && e.conformsToTechnicalDefinition) "Integrated stationary microturbine."],
   deadline turbine,
   -- Useful-energy ratios on a common BTU basis.
   [money (a && chp) (investmentBeforeBonds48 x)],
   [note (chp && b.sameSourceNoTransportOrDistribution) "Simultaneous or sequential use of one source."],
   [countWhen chp heat],
   [rateWhen (chp && heat > 0 && 5*b.thermalBtu ≥ heat) (10000*b.thermalBtu/heat)],
   [rateWhen (chp && heat > 0 && 5*b.electricalAndMechanicalBtu ≥ heat)
     (10000*b.electricalAndMechanicalBtu/heat)],
   [clause chp (!meetsEfficiency b && !biomass) (.rateBps (10000*heat/b.lowerHeatingValue))],
   deadline chp,
   [money (a && chp) (investmentBeforeBonds48 x)],
   [countWhen chp 15000000,countWhen chp 20000],
   [money (chp && b.electricalWatts*67000+50000000*b.horsepower > 50000000*67000) 0],
   [rateWhen (chp && b.lowerHeatingValue > 0) (10000*heat/b.lowerHeatingValue)],
   [countWhen chp heat],[countWhen chp b.lowerHeatingValue],
   [note chp "Measure efficiency and useful shares in BTU."],
   [clause chp (!b.sameSourceNoTransportOrDistribution) (.instruction "Exclude transport and distribution assets.")],
   [rateWhen biomass b.biomassSourceBps],
   [note biomass "Biomass efficiency exception."],
   [rateWhen (biomass && a) (min 10000 (50000*heat/(3*b.lowerHeatingValue)))],
   [money (a && small) (investmentBeforeBonds48 x)],
   [countWhen (small && w ≤ 100000) w],
   deadline small,
   [note (waste && e.conformsToTechnicalDefinition) "Electricity solely from waste heat of a nonelectricity business."],
   [countWhen (waste && w ≤ 50000000) w],
   [clause waste (combinedEligible b && !e.excludedFromChpByElection)
      (.instruction "Waste-heat property with no overlapping CHP treatment.")],
   deadline waste]

def storageAndNetworkRows (x : LegacyInvestment) : CreditRows :=
  let p := x.project
  let e := x.equipment
  let t := e.kind
  let w := p.nameplateWatts
  let a := legacyInvestmentEligible x
  let d := p.labor.began
  let store := storageType t
  let s := e.store
  let electrical := t == .electricStore
  let expansion := electrical && qualifiedExpansion s d
  let thermal := t == .heatStore
  let inside := thermal && s.hvacInteriorAndThermalMedium
  let gas := t == .biogas
  let grid := t == .microgrid
  let connected := grid && e.independentAndGridControlled
  let deadline := fun (cond : Bool) => [clause cond (d.year ≥ 2025) (CreditEffect.date d)]
  [[money (a && store) (investmentBasis48 x)],
   [countWhen (a && electrical) s.afterWh],
   [note (a && thermal) "Thermal storage."],
   [note expansion "Eligible capacity expansion."],
   [countWhen (expansion && s.beforeWh < 5000) s.afterWh],
   [countWhen (expansion && s.beforeWh ≥ 5000) (s.afterWh-s.beforeWh)],
   [money expansion (excludedPriorProperty x),note expansion "Use modification date."],
   [note (a && thermal) "Eligible interior heating or cooling storage."],
   [note inside "Direct HVAC connection."],
   [note inside "Add heat to or remove heat from a medium for later use."],
   [note inside "Supply residential or commercial interior."],
   [clause thermal (e.pool || combinedEligible e.combined || s.buildingOrStructure)
      (.instruction "Outside thermal storage exclusions.")],
   [money (thermal && e.pool) 0],[money (thermal && combinedEligible e.combined) 0],
   [money (thermal && s.buildingOrStructure) 0],deadline store,
   -- Biogas and controller requirements.
   [note (a && gas) "Qualified biogas system."],
   [note (gas && e.conformsToTechnicalDefinition) "§45K(c)(3) biomass feedstock."],
   [rateWhen (gas && e.rawMethaneBps ≥ 5200) e.rawMethaneBps],
   [rateWhen (gas && e.concentratedMethaneBps ≥ 5200) e.concentratedMethaneBps],
   [note (gas && e.capturesForSaleOrUse) "Productive use or sale."],
   [note (a && gas) "Include eligible gas cleaning and conditioning."],
   deadline gas,
   [money (a && grid) (investmentBasis48 x)],
   [note (grid && controllerEligible e w) "Part of eligible microgrid."],
   [note (grid && e.monitoringGridAndLoads) "Monitors and controls resources and loads."],
   [note (grid && controllerEligible e w) "Qualified electrical system."],
   [countWhen (grid && 4000 ≤ w && w ≤ 20000000) w],
   [note connected "Both modes of operation."],
   [note connected "Single controllable grid-connected entity."],
   [note connected "Also operates disconnected."],
   [clause grid e.bulkPowerSystem (.instruction "Outside bulk power system.")],
   deadline grid]

end TaxLaw.BusinessCreditsLaw
