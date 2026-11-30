import TaxLaw.RenewableResourceTests

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

def initialRenewableRows (x : RenewableClaim) : CreditRows :=
  let p := x.project
  let q := x.site
  let r := q.source
  let k := renewableKnown x
  let a := earlierOutputEligible x
  let old := p.service.year ≤ 2021
  let bond := newBondLaw p
  let discount := windDiscount p (windSite x)
  let less := fun (applicable : Bool) => [rateWhen (a && windSite x && old && applicable) (100*discount)]
  let year := p.labor.began.year
  [[money k (legacyOutput x+coalProductionAward x),
    requireReview (!k || (!fromCoal r && x.soldOrUsed.year != 2025)) "Confirm production tranche, vintage, registration, sale, rights and certification."],
   [fractional a (if old then 15 else 3) 1000],
   [countWhen a (saleEquivalent x)],
   [rateWhen a x.attributableSalesBps],
   [note (earlierSite p q) "Power from a qualifying renewable resource."],
   [clause k (!a) (.date x.produced), countWhen a (legacyYears p r)],
   [countWhen a (purchasedPower x+usedForHydrogen x)],
   [money a 0,note a "Calendar 2025 price phaseout is zero."],
   [fractional a 16 100],
   [fractional a 3 100],
   [rateWhen a 19971,fractional a (electricityMills x) 1000],
   [rateWhen (a && bond) 1500,rateWhen (a && !bond && r != .modifiedClosed) 5000],
   [money a (if bond then p.funding.proceedsUsed103 else preIraSupport p)],
   [money a p.funding.totalCapitalAdditions],
   [note a "Use cumulative accounts at year end and apply the construction-date financing rule."],
   [fractional (a && halfRateFacility p r) (electricityMills x) 1000],
   [countWhen (k && legacyYears p r == 5) 5],
   [clause (openBiomass r && r != .animal && p.service.stamp < 20041022) False (.date (legacyClock p r))],
   [countWhen (a && p.service.stamp > 20050808) 10],
   [rateWhen (a && windSite x) (100*discount)],
   less (year == 2017),less (year == 2018),less (year == 2019),less (year == 2020 || year == 2021)]

def priorRenewableSalesRows (x : RenewableClaim) : CreditRows :=
  let p := x.project
  let q := x.site
  let k := renewableKnown x
  let a := earlierOutputEligible x
  let r := q.source
  let legacyWind := windSite x && p.service.stamp > 19990630
  let u := x.pre1987UtilityContract
  let historic := legacyWind && u.isSome
  let amended := historic && u.any utilityAmendment
  let contractNumber := fun (f : UtilityPrices → Nat) => countWhen historic ((u.map f).getD 0)
  let c := x.coal
  let coal := r == .refinedCoal
  let steel := r == .steelFuel
  let indian := r == .indianCoal
  let sale := coalSaleEligible x
  let original := x.soldOrUsed.year
  let n := coalProductionAward x
  [[note k "Apply source, related-party and attribution tests."],
   [clause k (!p.domestic && !p.possession) (.date x.soldOrUsed)],
   [note p.domestic "§638(1) United States."],
   [note p.possession "§638(2) possession."],
   [note k "Publish annual factor and reference price by April 1."],
   [rateWhen a 19971,note a "Use prior-year GDP deflator divided by 1992 value."],
   [note a "Annual price of same-source electricity under post-1989 domestic contracts."],
   [rateWhen k x.attributableSalesBps],
   [note x.unrelatedOrQualifyingExternalResale "§52(b) grouping and consolidated resale to an unrelated purchaser."],
   [note k "§52(d) estate and trust apportionment."],
   [note true "Former coordination paragraph repealed."],
   -- Pre-1987 power-purchase contracts and amendments.
   [countWhen (utilityRestricted x) 0],
   [clause legacyWind False (.date p.service)],
   [note historic "Utility contract originally made before 1987."],
   [countWhen amended (purchasedPower x)],
   [note (historic && u.any (·.amended)) "Prices established by contract amendment."],
   [contractNumber permittedPremium],
   [contractNumber (fun v => v.annual94Through98.sum/5)],
   [contractNumber estimateOrPeak],
   [note amended "Restrict prices or buyers for annual excess."],
   [note amended "Cap excess utility sales at avoided cost."],
   [note amended "Third-party sales require agreed advance notice."],
   [note historic "Use statutory PURPA avoided-cost prices and prorate partial years."],
   -- Refined coal and steel fuel.
   [money (k && (coal || steel)) n,
    requireReview (fromCoal r && original ≤ 2021 && !coalRateKnown x) "Verify indexed sale-year rates and previous credit uses."],
   [clause (sale && coal) False (.date x.produced)],
   [clause (sale && coal) False (.date x.soldOrUsed)],
   [note (sale && coal) "Unrelated sale."],
   [note (sale && coal) "Sale within ten years of original service."],
   [money (sale && coal) (DRD.ratio (min 8750 c.priceAboveIndexedThresholdThousandths) 8750 (coalPreReduction x))],
   [fractional (sale && coal) c.priceAboveIndexedThresholdThousandths 1000,
    note coal "Compare annual feedstock price to 170% of adjusted 2002 price."],
   [fractional coal 875 100],
   [note coal "Apply financing, domestic production, price, attribution and related-person rules."],
   [money steel n],
   [note steel "Compute steel and other coal separately."],
   [note steel "Special hours, quantity and price rules."],
   [fractional (sale && steel) c.indexedThousandthDollars 1000],
   [countWhen steel (max p.service.stamp 20081001),countWhen steel (steelThrough p)],
   [money steel 0,note steel "No coal price reduction."],
   [clause steel False (.date p.service)],
   [countWhen steel (c.btu/boeUnit)],
   [money (r == .landfillGas && q.credited45K) 0],
   [money (coal && q.credited45K) 0],
   [note steel "Steel portion excepted from former §29 and §45K bar."],
   -- Indian coal.
   [money indian n],
   [clause indian (!sale) (.date x.produced)],
   [clause indian (!sale) (.date x.soldOrUsed)],
   [note (indian && x.unrelatedOrQualifyingExternalResale) "External sale includes eligible ultimate sale through other persons."],
   [note (indian && sale) "Production and sale within 2006–2021."],
   [fractional (indian && sale) c.indexedThousandthDollars 1000],
   [fractional (indian && 2006 ≤ original && original ≤ 2009) 150 100],
   [money (indian && original ≥ 2010 && original ≤ 2021) 2],
   [note (indian && sale && original > 2006) "Index against 2005 GDP deflator."],
   [note indian "Apply financing, domestic, attribution and related-party limits."]]

def renewablePlanRows (x : RenewableClaim) : CreditRows :=
  initialRenewableRows x ++ renewableLaborRows x ++ renewableBonusRows x ++
  powerResourceRows x ++ renewableSiteRows x ++ priorRenewableSalesRows x ++
  cooperativeUse x.patrons (legacyOutput x+coalProductionAward x) ++
  [[money x.site.gasFromCreditedBiogas 0],
   [countWhen (earlierOutputEligible x) (usedForHydrogen x)],
   [countWhen (x.hydrogenKwh > 0) x.hydrogenKwh],
   [clause (x.hydrogenKwh > 0) (!x.qualified45vVerifiedUse)
      (.instruction "Verified production and use in a qualifying §45V hydrogen facility.") ]]

inductive EarlierProductionIssue where
  | renewableOutput (claim : RenewableClaim)
  deriving Repr, ToJson, FromJson
def outputVintagePlan : EarlierProductionIssue → Plan CreditEffect
  | .renewableOutput x => ⟨"US:45",renewablePlanRows x⟩
abbrev oldProductionRule := readPlan outputVintagePlan
theorem oldProduction_cases (k : String) (x : EarlierProductionIssue) (v : Judgments CreditEffect) :
    resolve (oldProductionRule k) x = some v ↔ permits (oldProductionRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
