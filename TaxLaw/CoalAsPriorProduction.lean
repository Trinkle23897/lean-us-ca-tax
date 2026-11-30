import TaxLaw.EarlierRenewableSales

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open California (Date)

def steelThrough (p : OlderProject) := max 20091231 (ISO.afterMonths p.service 12).stamp
def reducedCoalEmissions (x : RenewableClaim) :=
  let fossil := x.coal
  let threshold := if x.project.service.year ≥ 2009 then 4000 else 2000
  fossil.reducedNitrogenBps ≥ 2000 && max fossil.reducedSulfurBps fossil.reducedMercuryBps ≥ threshold

def coalRule (x : RenewableClaim) : Bool :=
  let s := x.project.service
  match x.site.source with
  | .steelFuel => x.coal.wasteSludgeProcessForCoke && s.year < 2010 &&
       x.produced.stamp ≥ 20081001 && x.soldOrUsed.stamp ≤ steelThrough x.project
  | .indianCoal => (x.coal.tribalReservesJune2005 || x.coal.trustReservesJune2005) &&
       x.produced.year ≥ 2006 && x.soldOrUsed.year ≤ 2021
  | .refinedCoal => s.stamp > 20041022 && s.year < 2012 && !x.site.credited45K &&
       x.coal.expectedSteam && reducedCoalEmissions x && (s.year ≥ 2009 || x.coal.valueAddedBps ≥ 5000) &&
       creditPeriodContains s 10 x.produced && creditPeriodContains s 10 x.soldOrUsed
  | _ => false
def coalRateKnown (x : RenewableClaim) :=
  x.coal.annualRatesAndPriorUsesVerified && x.coal.indexedThousandthDollars > 0 &&
    (x.soldOrUsed.year != 2021 || (x.coal.priceAboveIndexedThresholdThousandths == 0 &&
      x.coal.indexedThousandthDollars == (if x.site.source == .refinedCoal then 7384 else 2600)))
def coalSaleEligible (x : RenewableClaim) :=
  renewableKnown x && coalRateKnown x && x.soldOrUsed.year ≤ 2021 &&
    electionAllowsProduction x.project && (x.project.domestic || x.project.possession) &&
    x.unrelatedOrQualifyingExternalResale && coalRule x
def coalPreReduction (x : RenewableClaim) :=
  let steel := x.site.source == .steelFuel
  let units := if steel then x.coal.btu else x.coal.tons
  let divisor := if steel then boeUnit else 1
  DRD.ratio (x.coal.indexedThousandthDollars*x.attributableSalesBps) (10000000*divisor) units
def coalProductionAward (x : RenewableClaim) :=
  let pre := coalPreReduction x
  let n := if x.site.source == .refinedCoal then
    DRD.ratio (8750-x.coal.priceAboveIndexedThresholdThousandths) 8750 pre else pre
  if coalSaleEligible x then financeProduction x.project false n else 0

def renewableLot (x : RenewableClaim) : Option CreditLot := do
  let p := x.project
  guard (renewableKnown x && !p.products.directPay6417 && !x.patrons.timelyPatronageElection &&
         x.patrons.priorReduction == 0)
  let historic := fromCoal x.site.source
  let n := if historic then coalProductionAward x else legacyOutput x
  let earlier := if historic then x.coal.earlierApplications else 0
  guard (earlier ≤ n && (if historic then coalSaleEligible x else
     x.soldOrUsed.year == 2025 && (p.service.year ≤ 2021 || projectIncreased p ||
       p.labor.recordsRatesAllContractorsAndReliefConfirmed)))
  let lot : CreditLot :=
    {component := .c45, origin := x.soldOrUsed.year, dollars := n-earlier,
     firstCarryYear := x.soldOrUsed.year-1,service := some p.service,generated := some x.produced,
     indianCoal := x.site.source == .indianCoal}
  guard (validBusinessLot lot)
  return lot

theorem coal_no_new_2025 (x : RenewableClaim) (year : x.soldOrUsed.year ≥ 2025) :
    coalProductionAward x = 0 := by
  have tooLate : ¬ x.soldOrUsed.year ≤ 2021 := by omega
  simp [coalProductionAward,coalSaleEligible,tooLate]

def lastCoalSale (day : Nat) : RenewableClaim :=
  let p := renewableBill.project
  let plant := {p with service := ⟨2011,12,21⟩,labor := {p.labor with began := ⟨2011,1,1⟩},funding := ⟨0,0⟩}
  {renewableBill with
    project := plant,site := resourceOwner .refinedCoal,produced := ⟨2021,12,16⟩,soldOrUsed := ⟨2021,12,day⟩,
    soldKwh := 0, hydrogenKwh := 0,qualified45vVerifiedUse := false,coal :=
      {expectedSteam := true,reducedNitrogenBps := 2000, reducedMercuryBps := 4000,tons := 1000,
       indexedThousandthDollars := 7384,earlierApplications := 1200,annualRatesAndPriorUsesVerified := true}}
theorem coal_sale_anniversary :
    coalProductionAward (lastCoalSale 20) = 7384 ∧
    (renewableLot (lastCoalSale 20)).map CreditLot.dollars = some 6184 ∧
    coalProductionAward (lastCoalSale 21) = 0 := by decide +kernel

theorem renewable_credit_crosses_fourth_anniversary :
    (renewableLot (windYear ⟨2021,11,5⟩)).map setFor = some .ordinary ∧
    (renewableLot (windYear ⟨2021,11,6⟩)).map setFor = some .specified ∧
    (renewableLot renewableBill).map poolFor = some .applicable6417 := by decide +kernel

end TaxLaw.BusinessCreditsLaw
