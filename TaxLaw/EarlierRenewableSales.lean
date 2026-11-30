import TaxLaw.OlderRenewableFacility
import TaxLaw.NonconventionalFuel

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open California (Date)

/-- Annual 1994–1998 quantities and the pricing restriction under a
    pre-1987 utility contract. Partial-year quantities here are annualized. -/
structure UtilityPrices where
  amended : Bool
  annual94Through98 : List Nat
  contractEstimate : Option Nat
  aboveAvoidedCostLimit : Nat
  excessRestrictedToAvoidedCostOrThirdPartyWithNotice : Bool
  deriving Repr, ToJson, FromJson

def estimateOrPeak (u : UtilityPrices) :=
  u.contractEstimate.getD ((u.annual94Through98.drop 2).foldl max 0)
def permittedPremium (u : UtilityPrices) :=
  max (u.annual94Through98.sum/5) (estimateOrPeak u)
def utilityAmendment (u : UtilityPrices) :=
  u.amended && u.annual94Through98.length == 5 && u.aboveAvoidedCostLimit ≤ permittedPremium u &&
    u.excessRestrictedToAvoidedCostOrThirdPartyWithNotice

structure CoalRecords where
  expectedSteam : Bool := false
  reducedNitrogenBps : Nat := 0
  reducedSulfurBps : Nat := 0
  reducedMercuryBps : Nat := 0
  valueAddedBps : Nat := 0
  wasteSludgeProcessForCoke : Bool := false
  tribalReservesJune2005 : Bool := false
  trustReservesJune2005 : Bool := false
  tons : Nat := 0
  btu : Nat := 0
  indexedThousandthDollars : Nat := 0
  priceAboveIndexedThresholdThousandths : Nat := 0
  earlierApplications : Nat := 0
  annualRatesAndPriorUsesVerified : Bool := false
  deriving Repr, ToJson, FromJson

/-- One facility, one homogeneous block of output. Split §38(c)(4)
    classes at the four-year anniversary. Sale volumes exclude own use.
    Hydrogen-use volumes exclude ordinary sales. -/
structure RenewableClaim where
  project : OlderProject
  site : ResourceSite
  produced : Date
  soldOrUsed : Date
  attributableSalesBps : Nat
  unrelatedOrQualifyingExternalResale : Bool
  soldKwh : Nat := 0
  hydrogenKwh : Nat := 0
  qualified45vVerifiedUse : Bool := false
  pre1987UtilityContract : Option UtilityPrices := none
  coal : CoalRecords := {}
  patrons : AgriculturalCooperative
  productionClassAndAllocationsConfirmed : Bool
  deriving Repr, ToJson, FromJson

def renewableKnown (x : RenewableClaim) :=
  let p := x.project
  projectTermsKnown p && resourceKnown x.site && x.productionClassAndAllocationsConfirmed &&
    x.produced.valid && x.soldOrUsed.valid && p.service.stamp ≤ x.produced.stamp &&
    x.produced.stamp ≤ x.soldOrUsed.stamp && x.attributableSalesBps ≤ 10000 &&
    (newBondLaw p || preIraSupport p == 0 || p.funding.totalCapitalAdditions > 0)
def windSite (x : RenewableClaim) := windEnergy (legacyTech x.site.source)
def utilityRestricted (x : RenewableClaim) :=
  windSite x && x.project.service.stamp > 19990630 &&
    x.pre1987UtilityContract.any (fun u => !utilityAmendment u)
def purchasedPower (x : RenewableClaim) :=
  if x.unrelatedOrQualifyingExternalResale && !utilityRestricted x then x.soldKwh else 0
def usedForHydrogen (x : RenewableClaim) :=
  if x.qualified45vVerifiedUse then x.hydrogenKwh else 0
def generationBps (x : RenewableClaim) :=
  if x.site.source == .hydroExpansion then x.site.fercExpansionBps.getD 0 else 10000
def saleEquivalent (x : RenewableClaim) :=
  DRD.ratio (generationBps x*x.attributableSalesBps) 100000000 (purchasedPower x+usedForHydrogen x)
def electricityMills (x : RenewableClaim) :=
  let basic := if x.project.service.year ≤ 2021 then 30 else 6
  if halfRateFacility x.project x.site.source then basic / 2 else basic
def electionAllowsProduction (p : OlderProject) :=
  p.election == .oldOutput && !p.cashGrant1603 &&
    !p.priorOrCurrent.any (fun c => c == .energy || c == .cleanOutput || c == .cleanInvestment)
def earlierOutputEligible (x : RenewableClaim) :=
  let p := x.project
  let q := x.site
  renewableKnown x && electionAllowsProduction p && earlierSite p q &&
    x.soldOrUsed.year == 2025 && creditPeriodContains (legacyClock p q.source) (legacyYears p q.source) x.produced &&
    (!p.products.directPay6417 || p.service.year > 2022)
def outputMultiplier (p : OlderProject) := pwaMultiplier (p.service.year > 2021 && projectIncreased p)
def olderEnergyBonuses (p : OlderProject) (offshore : Bool) :=
  (if legacyCommunity p then 1 else 0) + (if legacyContent p offshore then 1 else 0)
def oldDirectPct (p : OlderProject) (offshore : Bool) :=
  directPayPct p.products (legacyContent p offshore) p.netWatts p.labor.began

/-- 2025 Form 8835. Keep mill precision through the multiplier and
    bonuses. The annual price phaseout is zero under 90 FR 22438. -/
def legacyOutput (x : RenewableClaim) :=
  let p := x.project
  let offshore := x.site.source == .offshoreWind
  let rate := electricityMills x * outputMultiplier p * (10+olderEnergyBonuses p offshore)
  let before := DRD.ratio rate 10000 (saleEquivalent x)
  let net := financeProduction p (x.site.source == .modifiedClosed) before
  let reduction := windDiscount p (windSite x)
  if !earlierOutputEligible x then 0 else DRD.ratio ((100-reduction)*oldDirectPct p offshore) 10000 net

def renewableBill : RenewableClaim :=
  {project := olderSolar .oldOutput, site := resourceOwner .solar, produced := ⟨2025,11,5⟩,
   soldOrUsed := ⟨2025,11,6⟩, attributableSalesBps := 10000,unrelatedOrQualifyingExternalResale := true,
   soldKwh := 900000,hydrogenKwh := 100000,qualified45vVerifiedUse := true,
   patrons := (cleanFacility .oldOutput 15).patrons,productionClassAndAllocationsConfirmed := true}

def windYear (placed : Date) : RenewableClaim :=
  let p := renewableBill.project
  {renewableBill with
    site := resourceOwner .wind, project := {p with service := placed,labor := {p.labor with began := ⟨2019,6,20⟩}}}

theorem wind_service_dates :
    legacyOutput (windYear ⟨2021,12,31⟩) = 9000 ∧
    legacyOutput (windYear ⟨2022,1,1⟩) = 22500 ∧
    legacyOutput (windYear ⟨2023,1,1⟩) = 27000 ∧
    legacyOutput renewableBill = 30600 ∧
    legacyOutput {renewableBill with qualified45vVerifiedUse := false} = 27540 := by decide +kernel

theorem output_construction_closed (x : RenewableClaim) (late : x.project.labor.began.year ≥ 2025) :
    legacyOutput x = 0 := by
  have expired : ¬ x.project.labor.began.year < 2025 := by omega
  simp [legacyOutput,earlierOutputEligible,earlierSite,expired]

end TaxLaw.BusinessCreditsLaw
