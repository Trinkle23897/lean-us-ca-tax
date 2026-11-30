import TaxLaw.QuarterlyFuelMixtures

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw

-- The first four mixture regimes closed before 2025. Their prior
-- rates still matter to a current separation or diversion under (f).
def endedMixRules (x : FuelQuarter) : CreditRows :=
  let known := fuelQuarterKnown x
  let classRows := fun (facts : List String) => facts.map (fun s => [note true s])
  [[requireReview (!known) "Confirm quarter, per-gallon qualification, prior allowances and §4081 liability"],
   [clause known False (.cents (offsets4081 x)), note true "Only §6426(k) can generate an offset against 2025 §4081 liability"],
   [money true 0, note true "Alternative fuel offset against §4041 expired"],
   [note true "Former alternative fuel and mixture claims require §4101 registration"]] ++
  classRows [
    "Alcohol at the statutory amount times gallons blended for sale or business use",
    "Identify the historical applicable amount",
    "Apply the general annual rate, subject to non-ethanol and Secretary exceptions",
    "51 cents before 2009",
    "45 cents after 2008",
    "60 cents for entirely non-ethanol alcohol",
    "Use 51 cents after 2008 with the required §40(h)(3)(B) determinations in preceding years",
    "Mix alcohol and taxable fuel",
    "Producer sells for use as fuel",
    "Producer uses as fuel",
    "Pre-tax-event refinery ether mixture deemed sold for fuel only upon removal",
    "Use statutory alcohol and taxable fuel definitions",
    "Methanol and ethanol subject to the exclusions",
    "Exclude petroleum, natural gas and coal or peat alcohol",
    "At least 190 proof excluding denaturants",
    "Eligible ETBE and other ether alcohol-gallon equivalents count",
    "Taxable fuel as in §4083(a)(1)",
    "Include approved denaturants limited to two percent of combined alcohol volume"] ++
  [[money true 0, note true "Alcohol sales, uses and removals ended in 2011"]] ++
  classRows [
    "Biodiesel at the statutory amount times biodiesel gallons blended for sale or business use",
    "One dollar per qualifying gallon",
    "Producer blends biodiesel and §4083(a)(3) diesel subject to the statutory definition",
    "Producer sells for fuel use",
    "Producer uses as fuel",
    "Producer certificate identifies product, biodiesel and agri-biodiesel percentages",
    "Use §40A definitions"] ++
  [[money true 0, note true "Biodiesel mixture sales, uses and removals ended in 2024"]] ++
  classRows [
    "50 cents per gallon or equivalent for qualifying road vehicle, boat or aviation sale or use",
    "Use the statutory alternative fuel classes",
    "Liquefied petroleum gas",
    "P Series fuels under 42 USC §13211(2)",
    "Compressed or liquefied natural gas",
    "Qualifying coal or peat Fischer-Tropsch fuel",
    "Compressed or liquefied biomass gas",
    "Biomass liquid fuel",
    "Exclude ethanol, methanol, biodiesel and fuels derived from paper or pulp production",
    "Nonliquid gasoline gallon equivalent uses 124,800 higher-heating-value Btu",
    "Coal gasification facility must certify separation and sequestration",
    "Use the statutory percentage of carbon dioxide emissions",
    "50 percent for production October 1 through December 30, 2009",
    "75 percent thereafter"] ++
  [[money true 0, note true "Alternative fuel sales and uses ended in 2024"]] ++
  classRows [
    "50 cents per gallon of alternative fuel in a business mixture",
    "Taxable fuel mixed with a qualifying alternative fuel other than classes (d)(2)(A),(C),(E)",
    "Producer sells for fuel use","Producer uses as fuel"] ++
  [[money true 0, note true "Alternative fuel mixtures ended in 2024"]]

def activeMixRules (x : FuelQuarter) : CreditRows :=
  let known := fuelQuarterKnown x
  let prior := x.diversions
  let sales := x.aviationSales
  let air := sales.filter fun q => SpecialExcise.mixture (qualifyingAviation q)
  let countSales := fun (keep : AviationSale → Bool) =>
    ((sales.filter keep).map (·.lot.eligiblePortionGallons)).sum
  let sold := fun q => SpecialExcise.mixture (qualifyingAviation q)
  [[note (!prior.isEmpty) "Tax on subsequent separation or misuse"],
   [note (prior.any (·.originalCreditConfirmed)) "Prior credit determined on the mixture's alcohol or biodiesel"],
   [note (!prior.isEmpty) "Impose the tax on the person separating or misusing it"],
   [countWhen known ((prior.filter (·.separated)).map MixtureDiversion.affectedGallons).sum],
   [countWhen known ((prior.filter (fun q => !q.separated && q.usedOtherThanFuel)).map MixtureDiversion.affectedGallons).sum],
   [clause known False (.cents (totalDiversion x)), note known "Prior applicable rate times affected gallons"],
   [note (!prior.isEmpty) "Apply compatible §4081 rules and penalties"],
   [note true "Use similar §40(c) coordination rules"],
   [note true "Exclude alternative fuels creditable under (b), (c), §§40, 40A or 40B"],
   [note true "Alcohol both made and intended for fuel use abroad is excluded"],
   [note true "Apply the parallel foreign rule to biodiesel and alternative fuel"],
   [note true "Include US possessions"],
   [note true "Adjust gallons and equivalents under the liquefied gas rules"],
   [note true "LPG uses the §4041(a)(2)(C) gasoline energy equivalent"],
   [note true "LNG uses the §4041(a)(2)(D) diesel energy equivalent"],
   [clause known False (.cents (eligibleExcise x)),
    clause known False (.cents (offsets4081 x-previous4081 x)),
    note true "No 2025 direct refund of an excess under §6427(e) or §34"],
   [countWhen known (countSales sold)],
   [note known "Eligible gallons times base plus lifecycle supplement"],
   [clause known False (.cents 125)],
   [note known "One cent per certified percentage point over fifty, at most fifty cents"] ++
     air.map (fun a => clause known False (.cents (oldAirRate a.lot-125))),
   [note true "Use §40B fuel, lifecycle reduction and qualified mixture definitions"],
   [note true "Apply analogous registration, independent certification and supporting-data requirements"],
   [countWhen known (countSales (fun q => SpecialExcise.overlap45Z (qualifyingAviation q))),
    note true "Test §45Z ignoring (a)(1)(A). Preserve earlier sales only to the extent paid or allowed by July 4, 2025"],
   [money (x.quarter == 4) 0, note true "Last qualifying sale or use September 30, 2025"]]
end TaxLaw.BusinessCreditsLaw
