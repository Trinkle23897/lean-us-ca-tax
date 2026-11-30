import TaxLaw.MarketEntries
import TaxLaw.ChoiceAndDistribution
import TaxLaw.ElectionContinuityForS

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

def soleTenant : Conditional.OwnerKind → Bool
  | .proprietor _ => true
  | _ => false

def rentalUse : Conditional.BusinessUse → Nat
  | .building .. => 1
  | .equipment .. => 2
  | _ => 0

def certifiedShare : Conditional.BusinessUse → Nat
  | .building _ _ c _ => c
  | _ => 0

def zoneInvoice : Conditional.Financial → Bool
  | .debt _ _ r => r
  | _ => false

structure EnterpriseSelection where
  movedBorder : Bool := false
  failureOfAssurances : Bool := false
  failureOfPlan : Bool := false
  cost179 : Nat := 0
  ceases : Bool := false
  term : StockExclusionLaw.Term
  selection : StockExclusionLaw.Selection
  slots : StockExclusionLaw.Allotment
  residence : Option StockExclusionLaw.Community := none
  testing : Option StockExclusionLaw.UserWindow := none
  bond : Option StockExclusionLaw.Bond := none
  refund : Option StockExclusionLaw.Refunding := none
  failure : Option StockExclusionLaw.EndUse := none
  tenant : Option Conditional.Tenant := none
  walls : Option StockExclusionLaw.Renovation := none
  lease : Option (California.Date × California.Date × California.Date) := none
  swap : Option Elections.SwapZone := none
  replacementDate : Option California.Date := none
  costOrder : Option (List Nat) := none
  guidance : Option (Nat × Nat × Bool × Bool) := none
  deriving Repr, FromJson, ToJson

structure DevelopmentZone where
  eligible : Option Bool
  current : Option (Nat × Bool)
  selected : Bool
  couldRevoke : Bool
  residence : Option (Bool × Bool)
  testing : Option (Nat × Bool)
  exempt : Option StockExclusionLaw.Exemptions
  preserved : Option Bool
  deniedInterest : Option Bool
  tenant : Option Bool
  property : Option Bool
  facilityWalls : Option Bool
  leaseDate : Option California.Date
  extraExpense : ((Nat × Nat) × Bool)
  acquisition : Option Bool
  gains : Option (Nat × Nat)
  basisAndOriginal1202 : Option (List Nat × List Nat)
  intervention : Option (Bool × Bool × Bool)
  deriving Repr, DecidableEq, ToJson

def considerDevelopment (x : EnterpriseSelection) : DevelopmentZone :=
  let active (d : California.Date) :=
    (StockExclusionLaw.term { x.term with query := d }).any (fun z => z.2)
  let tenant := x.tenant.bind StockExclusionLaw.zoneEntity
  let walls := x.walls.map (StockExclusionLaw.propertyEligible false)
  let selected := x.selection.nominator.round == x.term.round && x.slots.round == x.term.round &&
    StockExclusionLaw.considered x.selection == some true && StockExclusionLaw.quota x.slots &&
    StockExclusionLaw.possibleTerm x.term && x.term.actuallyGranted
  let empowered := x.term.round != .community && active x.term.query
  let writeOff := empowered && tenant == some true && walls == some true
  let window := x.replacementDate.bind StockExclusionLaw.acquiredInZone
  let sale := x.swap.bind fun q =>
    if q.beginYear > x.term.query.year || q.beginYear+1 < x.term.query.year then none else
    let repl := x.replacementDate.getD (California.Statute.plusDays q.daysAfterSale x.term.query)
    let dates := active repl && StockExclusionLaw.acquiredInZone repl == some true &&
      repl == California.Statute.plusDays q.daysAfterSale x.term.query
    StockExclusionLaw.oldSale
      { q with electedSameEligibleZoneAsset := q.electedSameEligibleZoneAsset && empowered && dates }
  let bond := x.bond.bind fun z =>
    if z.zone != x.term.round then none else
    if active z.dateIssued then StockExclusionLaw.waivers z
    else some (StockExclusionLaw.Exemptions.mk false false false false)
  { eligible := StockExclusionLaw.considered x.selection
    current := StockExclusionLaw.term x.term
    selected := selected
    couldRevoke := StockExclusionLaw.canRevoke (x.movedBorder,!x.failureOfAssurances,!x.failureOfPlan)
    residence := x.residence.bind (StockExclusionLaw.residence)
    testing := x.testing.bind (StockExclusionLaw.accepted)
    exempt := bond
    preserved := x.refund.bind (StockExclusionLaw.preserves)
    deniedInterest := x.failure.bind (StockExclusionLaw.nondeductible)
    tenant := tenant
    property := walls
    facilityWalls := x.walls.map (StockExclusionLaw.propertyEligible true)
    leaseDate := x.lease.bind (StockExclusionLaw.leaseBack)
    extraExpense := StockExclusionLaw.enhanced (x.term.query.year,writeOff,x.cost179,x.ceases)
    acquisition := window
    gains := sale
    basisAndOriginal1202 := x.costOrder.bind (fun lots => sale.bind (fun s => StockExclusionLaw.assigned (s.2,lots)))
    intervention := x.guidance.bind (StockExclusionLaw.address) }

def applyConsiderDevelopment (x : EnterpriseSelection) := some (considerDevelopment x)

def zoneFinancing : EnterpriseSelection :=
  let d : StockExclusionLaw.District := ⟨.third,.general,[StockExclusionLaw.counted 3100],false,true⟩
  let a : Elections.Area := ⟨false,false,1100000,100000,2000,1,1,true,false,true⟩
  let l : StockExclusionLaw.Location := ⟨a,d,[],0,0,false,false,true⟩
  { term := StockExclusionLaw.zoneExpires 2025 12 31,
    selection := ⟨l,StockExclusionLaw.tribal .third,true,true,true⟩,
    slots := ⟨.third,1,0,100000,false,false,0,0⟩, cost179 := 50000,
    bond := some (StockExclusionLaw.supportedBond 100000), walls := some StockExclusionLaw.newWalls,
    tenant := some StockExclusionLaw.zoneCorporation, swap := some (StockExclusionLaw.zoneReplacement 2025),
    guidance := some (20000,1000,false,false) }

theorem designation_and_incentives_end_separately :
    let v := considerDevelopment zoneFinancing
    v.current = some (20251231,true) ∧ v.extraExpense.1.1 = 0 ∧ v.gains = some (60000,0) :=
  by decide +kernel

theorem facility_renovation_lower_threshold :
    let v := considerDevelopment zoneFinancing
    v.property = some false ∧ v.facilityWalls = some true ∧
    v.exempt.any (fun q => q.omitsVolumeCap146) := by decide +kernel

def designateRegionRows (x : EnterpriseSelection) : TradeRows :=
  let v := considerDevelopment x
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)
  let t := x.term
  let round := t.round
  let s := x.selection.nominator
  let l := x.selection.place
  let d := l.district
  let a := l.extentAfterPermittedOmissions
  let rural := Elections.agriculturalSecretary a
  let community := round == .community
  let third := round == .third
  let extra := StockExclusionLaw.supplemental round
  let time := StockExclusionLaw.timeOf round t.designation
  let enough := StockExclusionLaw.quota x.slots
  let named := StockExclusionLaw.nomination s
  let poverty := StockExclusionLaw.poverty d == some true

  List.flatten
    [[[ok v.selected],
      [ok (community && enough)],
      [ok (StockExclusionLaw.basicZone round && enough)],
      [ok time]],
     List.replicate 3 [num (v.current.map (fun z => z.1))],
     [[day t.governmentLimitAsValidlyExtended],
      [day t.revoked],
      [ok v.couldRevoke],
      [ok x.movedBorder],
      [ok (x.failureOfAssurances || x.failureOfPlan)],
      [ok named.2],
      [ok named.1]],
     List.replicate 4 [ok s.powersAndSatisfactoryWrittenAssurancesFromAll],
     [[ok s.determinedAccurate],
      [ok s.governmentsCertifyNoOverlap],
      [ok s.planContainsRequiredDevelopmentParticipationResourcesFundingBenchmarks],
      [ok s.demonstratesEligibilityAndIncludesOtherRequiredInformation]],
     List.replicate 6 [ok s.planContainsRequiredDevelopmentParticipationResourcesFundingBenchmarks],
     [[ok (StockExclusionLaw.noWrongMove s)],
      [ok (s.newBranchAffiliateOrSubsidiary && !s.employmentLossElsewhere)],
      [ok (!s.reasonToBelieveClosing)],
      [ok s.demonstratesEligibilityAndIncludesOtherRequiredInformation],
      [ok (round == .second && enough)],
      [ok (round == .second && time)],
      [ok (extra && poverty)]],
     List.replicate 3 [countIf extra ((d.tracts.filter StockExclusionLaw.industrial).length)],
     [[countIf (extra && StockExclusionLaw.exclusionsValid l) l.omittedAcres],
      [ok extra],
      [ok (extra && rural && l.singleRuralEmigrationDesignationBySecretary)],
      [countIf (extra && StockExclusionLaw.exclusionsValid l) l.omittedAcres],
      [countIf (extra && rural) a.squareMilesHundredths],
      [ok extra],
      [ok (extra && s.previouslyDesignatedEnterpriseCommunity)],
      [ok (extra && s.inReservation)],
      [ok (extra && s.inReservation && s.reservationBodyInterior)],
      [ok (third && enough)],
      [ok (third && time)],
      [ok third],
      [countIf third (x.slots.urbanLosses+x.slots.ruralLosses)]]]

def eligibleCensusRows (x : EnterpriseSelection) : TradeRows :=
  let v := considerDevelopment x
  let ok (b : Bool) := traceIf b "Applicable"
  let t := x.term
  let round := t.round
  let l := x.selection.place
  let d := l.district
  let j := d.reductionAuthorized
  let a := l.extentAfterPermittedOmissions
  let rural := Elections.agriculturalSecretary a
  let bound := Elections.populationBound a
  let community := round == .community
  let extra := StockExclusionLaw.supplemental round
  let poverty := StockExclusionLaw.poverty d == some true

  List.flatten
    [[[ok (v.eligible.any (fun z => z))],
      [countIf true bound]],
     List.replicate 3 [countIf (!rural) bound],
     [[countIf rural bound],
      [ok a.distressedAndDistrictCondition],
      [ok (StockExclusionLaw.bounds l)],
      [countIf (a.squareMilesHundredths ≤ (if rural then 100000 else 2000)) a.squareMilesHundredths],
      [countIf (0 < a.parcels && a.parcels ≤ (if rural && a.contiguousStates > 1 then 1 else 3)) a.parcels],
      [ok (!rural && a.contiguousStates ≤ 2)],
      [ok (rural && a.contiguousStates ≤ 3)],
      [ok (l.centralDistrictTractsBP.all (fun p => p ≥ (if community then 3000 else 3500)))],
      [ok poverty],
      [countIf true (StockExclusionLaw.firstFloor j)],
      [countIf true (StockExclusionLaw.secondCount d)],
      [countIf (!extra) (StockExclusionLaw.thirdCount d)]],
     List.replicate 4 [ok (!extra && d.tracts.any (fun z => z.figures.population == 0))],
     [[ok (!extra && d.tracts.any (fun z => z.figures.population < 2000 && z.figures.commercialIndustrialZoningBP > 7500))],
      [ok (community && j != .general)],
      [countIf (j == .allFirst) 1500],
      [countIf (j == .allSecond) 2000],
      [countIf (j == .allThird) 3000],
      [countIf (j == .specialThird) 2500],
      [ok (a.parcels > 1 && a.separateParcelPovertyOK)],
      [ok d.appropriateSecretaryAndDataConfirmed],
      [ok (v.eligible.any (fun z => z))],
      [ok x.selection.planAndAssurancesConsidered],
      [ok x.selection.agencyCriteriaApplied],
      [ok (a.qualifyingAlaskaHawaiiBlockGroups && a.nominatedPopulation ≤ bound)]]]

def regionOfficialsRows (x : EnterpriseSelection) : TradeRows :=
  let v := considerDevelopment x
  let ok (b : Bool) := traceIf b "Applicable"
  let t := x.term
  let round := t.round
  let s := x.selection.nominator
  let l := x.selection.place
  let d := l.district
  let a := l.extentAfterPermittedOmissions
  let rural := Elections.agriculturalSecretary a
  let extra := StockExclusionLaw.supplemental round
  let named := StockExclusionLaw.nomination s

  List.flatten
    [[[ok named.1],
      [ok named.1],
      [traceIf (!rural) "Housing and Urban Development"],
      [traceIf rural "Agriculture"],
      [ok rural],
      [ok a.outsideMSA],
      [ok a.agricultureUponConsultation],
      [ok (!rural)],
      [ok (s.inReservation && !extra)],
      [ok s.inReservation]],
     List.replicate 3 [ok s.localOrRecognizedCombination],
     [[ok named.1],
      [ok s.allStates],
      [ok s.developmentCorpStateChartered],
      [ok d.appropriateSecretaryAndDataConfirmed],
      [ok (v.current.any (fun z => z.2))]]]

def regionalIssueRows (x : EnterpriseSelection) : TradeRows :=
  let v := considerDevelopment x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)

  List.flatten
    [List.replicate 3 [ok (v.exempt.any (fun z => z.exemptFacility))],
     List.replicate 3 [ok (v.facilityWalls.any (fun z => z))],
     List.replicate 4 [ok (v.testing.any (fun z => z.2))],
     List.replicate 3 [ok (x.testing.any (fun z => z.year < StockExclusionLaw.initialTest z && z.expectedAtStartAndBonaFideEfforts))],
     [[ok (x.testing.any (fun z => z.year ≥ StockExclusionLaw.initialTest z + 3 && StockExclusionLaw.laterWindow z))],
      [ok (v.residence.any (fun z => z.1))],
      [ok (v.residence.any (fun z => z.1))],
      [ok (x.residence.any (fun z => 5*z.poverty.owned ≥ z.poverty.total))],
      [cashProjection x.residence (fun z => StockExclusionLaw.comparator z)],
      [cashProjection x.residence (fun z => z.statewideOrPossessionWideIncome)],
      [ok (x.residence.any (fun z => z.targetedByRegulation))],
      [traceIf x.residence.isSome "Use authorized equivalent tract"],
      [num (x.residence.map (fun z => StockExclusionLaw.localPercent z))],
      [num (x.residence.map (fun z => StockExclusionLaw.localPercent z))],
      [num (v.testing.map (fun z => z.1))],
      [num (v.testing.map (fun z => z.1))],
      [day (x.testing.map (fun z => z.issue))],
      [day (x.testing.map (fun z => z.firstServiceAfter))],
      [num (v.testing.map (fun z => z.1+2))],
      [ok (v.residence.any (fun z => z.2))],
      [ok (x.testing.any (fun z => z.separatelyEligibleTradeAsModified))],
      [ok (v.exempt.any (fun z => z.countedTowardOtherIssues))],
      [cashProjection x.bond (fun z => z.shares.allocatedMaximumSameZone)],
      [cashProjection x.bond (fun z => z.shares.allocatedMaximumAll)],
      [traceIf x.bond.isSome "Aggregate principal and related users"],
      [ok (v.exempt.any (fun z => z.landRestriction147c1AAnd147dLifted))]],
     List.replicate 3 [ok (x.bond.any (fun z => z.shares.principalAndIssuerGoodFaithCuredWithinReasonableTime))],
     [[ok (v.deniedInterest.any (fun z => z))],
      [ok (x.failure.any (fun z => z.facilityOrBusinessCeased))],
      [ok (x.failure.any (fun z => z.facilityOrBusinessCeased))],
      [ok (x.failure.any (fun z => z.onlyExpirationOrRevocation))],
      [ok (x.failure.any (fun z => z.causedByBankruptcy))]],
     List.replicate 3 [ok (v.exempt.any (fun z => z.omitsVolumeCap146))],
     [[ok (x.bond.any (fun z => z.shares.additionalDesignationEffective))],
      [cashProjection x.bond (fun z => Elections.specialCapacity z.shares)],
      [val (x.bond.any (fun z => z.shares.rural)) 60000000],
      [val (x.bond.any (fun z => !z.shares.rural && z.shares.population < 100000)) 130000000],
      [val (x.bond.any (fun z => !z.shares.rural && z.shares.population ≥ 100000)) 230000000],
      [ok (v.exempt.any (fun z => z.omitsVolumeCap146))],
      [ok (v.preserved.any (fun z => z))],
      [ok (x.refund.any (fun z => z.newPrincipal ≤ z.outstanding))],
      [day (x.refund.map (fun z => California.Statute.plusDays 90 z.refundIssued))],
      [ok (x.bond.any (fun z => StockExclusionLaw.specialRounds z))],
      [ok (x.bond.any (fun z => z.dateIssued.stamp < 20020101 && StockExclusionLaw.specialRounds z))],
      [ok (x.bond.any (fun z => z.dateIssued.stamp ≥ 20020101 && StockExclusionLaw.specialRounds z))]]]

def regionalExpenseRows (x : EnterpriseSelection) : TradeRows :=
  let v := considerDevelopment x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let t := x.term
  let round := t.round
  let community := round == .community
  let active := v.current.any (fun y => y.2) && !community

  [[val active v.extraExpense.1.1],
   [val active v.extraExpense.1.1],
   [val (active && t.query.year ≤ 2020) 35000],
   [val active x.cost179],
   [ratioIf true v.extraExpense.1.2 2],
   [ok v.extraExpense.2],
   [val (t.query.year > 2020) 0]]

def regionalReplacementRows (x : EnterpriseSelection) : TradeRows :=
  let v := considerDevelopment x
  let ok (b : Bool) := traceIf b "Applicable"

  List.flatten
    [[[cashProjection v.gains (fun z => z.1)],
      [cashProjection x.swap (fun z => z.newCost)],
      [cashProjection x.swap (fun z => z.previouslyUsed)]],
     List.replicate 4 [ok (x.swap.any (fun z => z.electedSameEligibleZoneAsset))],
     [[ok (v.acquisition.any (fun z => z))],
      [ok (v.acquisition.any (fun z => z))],
      [traceIf x.swap.isSome "Apply former 1400F"]],
     List.replicate 3 [ok (x.swap.any (fun z => !z.noOrdinaryOrNonintegralRealOrIntangible))],
     [[cashProjection x.swap (fun z => z.newCost)],
      [cashProjection v.gains (fun z => z.2)],
      [ok (x.swap.any (fun z => z.heldOverYearWithout1223))],
      [ok (x.swap.any (fun z => z.beginYear > 2020))]]]

def regionalOperatorRows (x : EnterpriseSelection) : TradeRows :=
  let v := considerDevelopment x
  let ok (b : Bool) := traceIf b "Applicable"
  let l := x.selection.place
  let a := l.extentAfterPermittedOmissions
  let qualified := v.tenant == some true
  let sole := x.tenant.any (fun z => soleTenant z.kind)
  let site := x.tenant.bind StockExclusionLaw.chosen
  let inTrade (p : Conditional.Sector → Bool) := x.tenant.any (fun z => z.sectors.any p)
  let farm := x.tenant.bind (fun z => (z.sectors.filterMap Conditional.Sector.principalFarmingAggregated).head?)
  let enter := x.tenant.bind (fun y => site.map (Conditional.prepare y))

  List.flatten
    [[[ok (v.tenant.any (fun z => z))],
      [ok (qualified && !sole)],
      [ok (qualified && sole)],
      [ok (qualified && !sole)],
      [ok (site.any Conditional.SiteFacts.everyTradeActiveInZone && !sole)],
      [cashProjection site (fun z => z.activeGrossInZone)],
      [ok (site.any Conditional.SiteFacts.useOfTangibleInZoneSubstantial)],
      [ok (site.any Conditional.SiteFacts.intangiblesUsedInEligibleActiveTradeSubstantial)],
      [ok (site.any Conditional.SiteFacts.servicesPerformedInZoneSubstantial)],
      [ok (enter.any (fun z => 100*z.zoneEmployees.owned ≥ 35*z.zoneEmployees.total))],
      [ok (enter.any (fun z => 20*z.collectiblesNotInventory < z.averageBasis))],
      [ok (enter.any (fun z => 20*z.disqualifiedFinancial < z.averageBasis))],
      [ok (qualified && sole)],
      [cashProjection site (fun z => z.activeGrossInZone)],
      [ok (site.any Conditional.SiteFacts.useOfTangibleInZoneSubstantial)],
      [ok (site.any Conditional.SiteFacts.intangiblesUsedInEligibleActiveTradeSubstantial)],
      [ok (site.any Conditional.SiteFacts.servicesPerformedInZoneSubstantial)],
      [ok (enter.any (fun z => 100*z.zoneEmployees.owned ≥ 35*z.zoneEmployees.total))],
      [ok (enter.any (fun z => 20*z.collectiblesNotInventory < z.averageBasis))],
      [ok (enter.any (fun z => 20*z.disqualifiedFinancial < z.averageBasis))],
      [ok sole],
      [ok (x.tenant.any (fun z => z.sectors.all Conditional.eligibleTrade))],
      [ok (x.tenant.any (fun z => z.sectors.all Conditional.eligibleTrade))]],
     List.replicate 3 [ok (inTrade (fun z => rentalUse z.kind == 1 && Conditional.rentalTest z.kind))],
     [[ok (inTrade (fun z => certifiedShare z.kind > 0))],
      [ok (inTrade (fun z => rentalUse z.kind == 2 && Conditional.rentalTest z.kind))],
      [ok (inTrade Conditional.Sector.predominantlyIntangiblesForSaleOrLicense)],
      [ok (inTrade (fun z => !Conditional.eligibleTrade z))],
      [ok (inTrade Conditional.Sector.facility144c6B)],
      [ok (inTrade (fun z => z.principalFarmingAggregated.any Elections.largeFarm))],
      [cashProjection farm (fun z => max z.unadjusted z.fairMarket)],
      [cashProjection farm (fun z => z.leased)],
      [ok (inTrade (fun z => z.principalFarmingAggregated.any Elections.largeFarm))],
      [ok farm.isSome],
      [cashProjection x.tenant (fun z => Conditional.financeOutside z)],
      [ok (x.tenant.any (fun z => z.financialBasis.any (fun a => !Conditional.nonqualified a.1 && !zoneInvoice a.1)))],
      [ok (x.tenant.any (fun z => z.financialBasis.any (fun a => zoneInvoice a.1)))],
      [ok (x.tenant.any (fun z => Conditional.extendedSite z.land))],
      [ok (x.tenant.any (fun z => z.land.inZone))],
      [ok (x.tenant.any (fun z => z.land.outZone))],
      [ok (x.tenant.any (fun z => z.land.insideSubstantialRelativeToOutside))],
      [ok (x.tenant.any (fun z => z.land.connects))],
      [ok (x.tenant.any (fun z => Conditional.extendedSite z.land))]]]

def regionalPropertyRows (x : EnterpriseSelection) : TradeRows :=
  let v := considerDevelopment x
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)

  [[ok (v.property.any (fun z => z))],
   [ok (v.property.any (fun z => z))],
   [ok (x.walls.any (fun z => z.qualifiedPurchaseAfterDesignation))],
   [ok (x.walls.any (fun z => z.originalUseStartsWithTaxpayer))],
   [ok (x.walls.any (fun z => z.substantiallyAllActiveUseInZone))],
   [ok (x.walls.any (fun z => z.eligible24MonthIntervals.any (StockExclusionLaw.rebuilt false)))],
   [day v.leaseDate]]

def regionalGuidanceRows (x : EnterpriseSelection) : TradeRows :=
  let v := considerDevelopment x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok v.intervention.isSome],
   [ok (v.intervention.any (fun z => z.1))],
   [ok (v.intervention.any (fun z => z.2.1))],
   [ok (v.intervention.any (fun z => z.2.2))]]

def zoneMeasuresCalcRule (k : String) (x : EnterpriseSelection) : Option (Resolution DevelopmentZone) := do
  guard (["US:1391","US:1392","US:1393","US:1394","US:1397A","US:1397B","US:1397C","US:1397D","US:1397F"].contains k)
  let r ← applyConsiderDevelopment x
  return .onlyWhen true r r

theorem zoneMeasuresCalc_exact (k : String) (x : EnterpriseSelection) (r : DevelopmentZone) :
    resolve (zoneMeasuresCalcRule k) x = some r ↔ permits (zoneMeasuresCalcRule k) x r :=
  prescribed_effect _ _ _

inductive ZoneMeasuresQuestion where
  | designateRegion (facts : EnterpriseSelection)
  | eligibleCensus (facts : EnterpriseSelection)
  | regionOfficials (facts : EnterpriseSelection)
  | regionalIssue (facts : EnterpriseSelection)
  | regionalExpense (facts : EnterpriseSelection)
  | regionalReplacement (facts : EnterpriseSelection)
  | regionalOperator (facts : EnterpriseSelection)
  | regionalProperty (facts : EnterpriseSelection)
  | regionalGuidance (facts : EnterpriseSelection)
  deriving Repr, ToJson, FromJson

def zoneMeasuresPlan : ZoneMeasuresQuestion → Plan TradeEffect
  | .designateRegion x => ⟨"US:1391",designateRegionRows x⟩
  | .eligibleCensus x => ⟨"US:1392",eligibleCensusRows x⟩
  | .regionOfficials x => ⟨"US:1393",regionOfficialsRows x⟩
  | .regionalIssue x => ⟨"US:1394",regionalIssueRows x⟩
  | .regionalExpense x => ⟨"US:1397A",regionalExpenseRows x⟩
  | .regionalReplacement x => ⟨"US:1397B",regionalReplacementRows x⟩
  | .regionalOperator x => ⟨"US:1397C",regionalOperatorRows x⟩
  | .regionalProperty x => ⟨"US:1397D",regionalPropertyRows x⟩
  | .regionalGuidance x => ⟨"US:1397F",regionalGuidanceRows x⟩

abbrev zoneMeasuresRule := readPlan zoneMeasuresPlan
theorem zoneMeasures_cases (k : String) (x : ZoneMeasuresQuestion) (v : Judgments TradeEffect) :
    resolve (zoneMeasuresRule k) x = some v ↔ permits (zoneMeasuresRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
