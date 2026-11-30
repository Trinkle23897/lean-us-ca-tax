import TaxLaw.NonconventionalFuel

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

def industrialFuelRows (x : FuelHistory) : CreditRows :=
  let k := sourceKnown x
  let a := fuelWindow x
  let c := modernCoke x
  let tight := x.source == .tightGas
  let biomass := x.source == .biomassGas
  let coke := x.source == .nonpetroleumCoke
  let late := extendedFuelPeriod x
  let baseSite := ordinaryFuelSite x
  let h := energySupport x
  let price := fun (apply : Bool) (v : Nat) => clause apply False (CreditEffect.cents v)
  -- Amount, reference price, financing and prior-credit offsets.
  [[money k (nonconventionalAmount x),
    money (remainingOldFuel x).isSome (((remainingOldFuel x).map CreditLot.dollars).getD 0),
    requireReview (!k || x.previousUses > nonconventionalAmount x) "Reconcile sale-year index, facilities, days, BTU and prior uses."],
   [price a (pricePerBoe x)],
   [countWhen a (acceptedBtu x / boeUnit), countWhen a (acceptedBtu x % boeUnit)],
   [clause a (!x.unrelatedOrConsolidatedExternalResale) (.date x.sale)],
   [rateWhen a x.taxpayerGrossSalesBps],
   [clause a c (.rateBps (min 10000 (DRD.ratio (wellheadExcess x) (oilPhaseWidth x) 10000)))],
   [price (a && !c) (wellheadExcess x)],
   [price (a && !c) (oilPhaseWidth x)],
   [rateWhen a x.deflatorBps,price (a && tight) 300],
   [money a (productionBeforeOffsets x)],
   [money a h],
   [money a x.grants],
   [money a x.taxExemptProceeds],
   [money a x.subsidizedFinancing],
   [money a x.aggregateCapital],
   [note k "Use closing cumulative accounts, including prior years."],
   [money a (min (unpaidEnergyOffset x) (productionBeforeOffsets x))],
   [money a x.investmentCredits],
   [money a (x.prior49and50+x.priorInvestmentOffsets)],
   [money a x.prior49and50],
   [money a x.priorInvestmentOffsets],
   [note (a && x.investmentCredits > 0) "Reduce subsequent §49(b)/50(a) recapture by applicable credit offsets."],
   [money a (min (unpaidRecoveryOffset x) (productionBeforeOffsets x-unpaidEnergyOffset x))],
   [money a x.priorRecoveryCredits],
   [money a x.priorRecoveryOffsets],
   -- Sources and attribution.
   [note (acceptableSource x) "Listed nonconventional fuel."],
   [countWhen (acceptableSource x) x.qualifyingBtu],
   [note (x.source == .shaleOrTarOil) "Shale or tar sands oil."],
   [note (gasProperty x || biomass) "Qualifying gas sources."],
   [note (gasProperty x) "Brine, Devonian shale, coal seams or tight formation."],
   [note biomass "Gas produced from biomass."],
   [note (x.source == .coalSynthetic || coke) "Coal synthetic fuel, including feedstock."],
   [clause (gasProperty x) (!x.gasCategoryApproved) (.instruction "Apply NGPA classification.")],
   [clause tight (!x.interstate1977 && !x.wellAfterStatutoryDate) (.instruction "Eligible tight formation.")],
   [note (tight && x.interstate1977) "Committed or dedicated to interstate commerce on April 20, 1977."],
   [note (tight && x.wellAfterStatutoryDate) "Well drilled after statutory enactment."],
   [note biomass "Organic feedstock."],
   [note biomass "Exclude oil, natural gas and their products."],
   [note biomass "Exclude coal, lignite and their products."],
   [note k "Apply domestic production and attribution tests."],
   [clause (acceptableSource x) (!x.domestic && !x.possession) (.count x.qualifyingBtu)],
   [note x.domestic "United States under §638(1)."],
   [note x.possession "Possession under §638(2)."],
   [note k "Secretary publishes prior-year price and inflation factor by April 1."],
   [countWhen k (if c then 2004 else 1979)],
   [price k x.wellheadPriceCents],
   [rateWhen k x.taxpayerGrossSalesBps],
   [money x.pre1980MarketableGas 0],
   [countWhen k boeUnit,note (x.source == .coalSynthetic || coke) "Count only qualifying-source BTU."],
   [countWhen k 42],
   [note x.unrelatedOrConsolidatedExternalResale "Apply §52(b) grouping and consolidated external resale."],
   [note k "Apply regulated §52(d) estate and trust apportionment."],
   -- Statutory production and sale periods.
   [money (x.sale.year > 2013) 0],
   [note baseSite "Site opened in 1980–1992."],
   [clause (x.well && baseSite) False (.date x.opening)],
   [clause (!x.well && baseSite) False (.date x.opening)],
   [countWhen (baseSite && !c) (fuelPeriodEnd x)],
   [note late "Extended biomass-gas or synthetic-fuel period."],
   [clause late False (.date x.opening)],
   [countWhen late (fuelPeriodEnd x)],
   [clause coke (!x.originalUseByTaxpayer) (.instruction "Original-use test for subsection (f).")],
   [note c "Special nonpetroleum coke period."],
   [money (a && c) (nonconventionalAmount x)],
   [countWhen c (max 20060101 x.opening.stamp)],
   [countWhen c (fuelPeriodEnd x)],
   [note c "Credit allowable solely under the coke provision."],
   [countWhen c (acceptedBtu x)],
   [countWhen c 2004],
   [note (coke && x.previousExtendedWindowCredit) "Prior or current subsection (f) award bars subsection (g)."],
   [note c "Reference-price phaseout waived."],
   [note (coke && x.steelInputAlreadyCredited) "§45 feedstock award bars subsection (g)."]]

inductive NonconventionalIssue where
  | fuelCoke (x : FuelHistory)
  deriving Repr, ToJson, FromJson

def industrialFuelPlan : NonconventionalIssue → Plan CreditEffect
  | .fuelCoke x => ⟨"US:45K",industrialFuelRows x⟩
abbrev oldIndustryRule := readPlan industrialFuelPlan
theorem oldIndustry_cases (k : String) (x : NonconventionalIssue) (v : Judgments CreditEffect) :
    resolve (oldIndustryRule k) x = some v ↔ permits (oldIndustryRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
