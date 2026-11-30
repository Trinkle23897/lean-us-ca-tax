import TaxLaw.MarketEntries
import TaxLaw.WelfareOwnerAndUses
import TaxLaw.WelfareIncomeSchedule
import TaxLaw.UnitaryUtilityAllocation
import TaxLaw.MedianIncomes

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
inductive WelfareWindow where
  | earlierVerified | fall2026 | january2027
  deriving Repr, DecidableEq, ToJson, FromJson

inductive ExemptOwner where
  | communityChest | fundFoundationOrCorporation | qualifiedLLC | managingNonprofitLP | managingLLCLP | veterans215 | college203
  deriving Repr, DecidableEq, ToJson, FromJson

inductive WelfarePurpose where
  | religionCharityScienceHospital | school | nursery | educationalFM | educationalTV | college | senior | lowerRental | moderateRental | shelter | employee | educationalCommunity
  deriving Repr, DecidableEq, ToJson, FromJson

inductive HousingRestriction where
  | none | agreement | recordedDeed | otherLegal
  deriving Repr, DecidableEq, ToJson, FromJson

inductive Tenancy where
  | occupied | turnover | repairs | otherVacancy
  deriving Repr, DecidableEq, ToJson, FromJson

inductive ContinuedIncome where
  | ordinary | federalCredit | publicAgreement | communityTrust
  deriving Repr, DecidableEq, ToJson, FromJson

inductive SecondaryUse where
  | none | ownerFundraising | otherFundraising | meeting
  deriving Repr, DecidableEq, ToJson, FromJson

structure AdditionalActivity where
  activity : SecondaryUse := .none
  intermittentIncidental : Bool := false
  certificatesFiled : Bool := false
  otherRequirements : Bool := false
  unrelatedTaxable : Bool := false
  advancesPurpose : Bool := false
  subject511 : Bool := false
  fundraisingMeeting : Bool := false
  maximumMeetingsPerWeek : Nat := 0
  needsDisregardForExclusiveUse : Bool := false
  deriving Repr, ToJson, FromJson

def ignoredActivity (x : AdditionalActivity) : Bool :=
  match x.activity with
  | .none => false
  | .meeting =>
    WelfareLand.stripMeeting x.intermittentIncidental x.fundraisingMeeting
      x.otherRequirements x.certificatesFiled x.maximumMeetingsPerWeek
  | a =>
    WelfareLand.stripOccasionalFundraising x.intermittentIncidental x.certificatesFiled
      (a == .ownerFundraising || x.otherRequirements) (!x.unrelatedTaxable) x.advancesPurpose
      (a == .otherFundraising) x.subject511

structure ModerateRents where
  initial : Nat
  smallAreaFairMarket : Nat
  affordableToModerate : Nat
  previousSameHousehold : Option Nat := none
  previousCountyAMI : Nat := 0
  latestCountyAMI : Nat := 0
  deriving Repr, ToJson, FromJson

def initialModerateRent (z : ModerateRents) :=
  z.initial < z.smallAreaFairMarket &&
    (z.smallAreaFairMarket > z.affordableToModerate || 10*z.initial ≤ 9*z.smallAreaFairMarket)

def permissibleRentChange (z : ModerateRents) (rent : Nat) :=
  match z.previousSameHousehold with
  | none => rent == z.initial
  | some prior => rent ≤ prior ||
    (z.previousCountyAMI > 0 && rent*z.previousCountyAMI ≤ prior*z.latestCountyAMI)

structure ResidentialUnit where
  number : Nat
  assignedAssessment : Nat := 0
  tenancy : Tenancy := .occupied
  reservedOrDesignated : Bool := false
  members : Nat
  householdIncome : Nat
  statutoryRent : Nat
  conflictingFinancingRent : Option Nat := none
  rent : Nat
  initialIncomeQualifiedOnEntryLien : Bool := false
  remainsRentRestricted : Bool := false
  separateVerifiedBand : Option WelfareIncomeBand := none
  assessorVerified100Pct : Option Nat := none
  tribalFundingIncomeLimit : Option Nat := none
  tribalFundingRentLimit : Option Nat := none
  moderateTerms : Option ModerateRents := none
  deriving Repr, ToJson, FromJson

def availableDueToTurnover (u : ResidentialUnit) :=
  u.reservedOrDesignated && (u.tenancy == .turnover || u.tenancy == .repairs)

def applicableWelfareRent (u : ResidentialUnit) :=
  u.conflictingFinancingRent.getD u.statutoryRent

def limitsAtLien (year : Nat) (county : String) (u : ResidentialUnit) : Option WelfareIncomeBand := do
  guard (u.members > 0)
  let b ← (welfareIncomeLimits year county u.members).orElse (fun _ => u.separateVerifiedBand)
  guard (b.lower > 0 && b.lower ≤ b.moderate && b.moderate ≤ b.increased)
  return b

/-- Five entries of LTA 2024/043 Attachment D are inconsistent with the other
published columns. Retain the printed table and require assessor confirmation for
the 100%-of-AMI continuation when it would depend on one of those entries. -/
def agencyIncomeBand (b : WelfareIncomeBand) (u : ResidentialUnit) : Option WelfareIncomeBand := do
  let valid := b.lower ≤ b.median && b.median ≤ b.moderate &&
    5*b.increased ≤ 7*b.median+7 && 7*b.median ≤ 5*b.increased+7
  if valid then return b
  let amount ← u.assessorVerified100Pct
  guard (amount > 0 && amount ≤ b.moderate)
  return {b with median := amount}

structure WelfareHousing where
  year : Nat := 2025
  decision : California.Date := ⟨2025,1,1⟩
  verifiedEarlier214 : Bool := false
  county : String := ""
  purpose : WelfarePurpose := .religionCharityScienceHospital
  owner : ExemptOwner := .fundFoundationOrCorporation
  organization : NonprofitAssetFacts
  civic : Option CharityUseFacts := none
  otherActivities : List AdditionalActivity := []
  schoolOwnerAndUseVerified : Bool := false
  collegeArticlesDedicate : Bool := false
  collegeDistributionProper : Bool := false
  communityEducationBeyondShareholders : Bool := false
  assessedPortion : Nat
  excludedCommercialValue : Nat := 0
  exclusivelyElderlyOrDisabledFamilies : Bool := false
  specialServices : Bool := false
  federal202231236811 : Bool := false
  units : List ResidentialUnit := []
  receives42 : Bool := false
  financingAndAgreementRents : Bool := false
  caltransDecreeNowSole501c3 : Bool := false
  qualifyingTrustLease402 : Bool := false
  restriction : HousingRestriction := .none
  continuousRestrictionCertified : Bool := false
  savingsCertifiedForAffordability : Bool := false
  sameOwnerOccupancyOnlyValueUsed : Nat := 0
  confirmed2028UnitCounting : Option Bool := none
  comparableSubsectionGUseVerified : Bool := false
  restrictionYears : Nat := 0
  certifiedModerateRentHistory : Bool := false
  newUnitsOrConversion : Option California.Date := none
  firstEligibleModerateLien : Nat := 0
  shelter50800Value : Nat := 0
  necessaryEmployeeHousingValue : Nat := 0
  employeeOrganizationQualified : Bool := false
  federalUnitNumber : Nat := 0
  federal : Option WelfareLand.Building := none
  deriving Repr, ToJson, FromJson

def welfareWindow (x : WelfareHousing) : Option WelfareWindow :=
  if !x.decision.valid || x.year < 2025 || x.decision.year < x.year then none
  else if x.year == 2025 || x.decision.stamp < 20260929 then
    if x.verifiedEarlier214 then some .earlierVerified else none
  else if x.year == 2026 then some .fall2026 else some .january2027

def ordinaryExemptOwner (x : WelfareHousing) :=
  x.owner == .fundFoundationOrCorporation || x.owner == .qualifiedLLC

def welfareOrganization (x : WelfareHousing) : NonprofitAssetFacts :=
  let college := x.owner == .college203 && x.collegeArticlesDedicate && x.collegeDistributionProper
  let entity := x.organization.entity.map fun o => if !college then o else
    {o with irrevocableDocuments := true, properDissolutionExceptPossibleReversion := true, titleReversion := false}
  {x.organization with fiscal := x.year, decision := x.decision, entity := entity}

def ownerAndUse (x : WelfareHousing) :=
  let ordinary := ordinaryExemptOwner x
  let civic := x.civic.map civicPropertyConditions
  let purpose := match x.purpose with
    | .religionCharityScienceHospital => ordinary || x.owner == .communityChest
    | .school => ordinary && x.schoolOwnerAndUseVerified
    | .nursery => ordinary && x.schoolOwnerAndUseVerified && civic.any (·.nurseryUse)
    | .educationalFM => ordinary && civic.any (·.educationalFM)
    | .educationalTV => ordinary && civic.any (·.educationalTV)
    | .college => ordinary || x.owner == .college203
    | .senior => ordinary && x.exclusivelyElderlyOrDisabledFamilies
    | .lowerRental | .moderateRental =>
      ordinary || [.veterans215,.managingNonprofitLP,.managingLLCLP].contains x.owner
    | .shelter => ordinary
    | .employee => ordinary && x.employeeOrganizationQualified
    | .educationalCommunity =>
      (ordinary || x.owner == .communityChest) && x.communityEducationBeyondShareholders
  (assessNonprofitUse (welfareOrganization x)).qualified && purpose &&
    x.otherActivities.all (fun q => !q.needsDisregardForExclusiveUse || ignoredActivity q)

def documentedRestriction (x : WelfareHousing) :=
  x.restriction != .none && x.continuousRestrictionCertified &&
    (x.owner != .managingNonprofitLP || x.restriction != .otherLegal)

def moderateCounty (name : String) :=
  ["Alameda","Sacramento","San Francisco"].contains name

def moderateLiens (first current : Nat) :=
  2027 ≤ first && first < 2030 && first ≤ current && current < first+15

def eligibleModerateConstruction (x : WelfareHousing) :=
  x.newUnitsOrConversion.any fun d => d.valid && 20270101 ≤ d.stamp && d.stamp < 20300101 &&
    d.stamp ≤ x.year*10000+101

def moderateHousingProject (x : WelfareHousing) :=
  eligibleModerateConstruction x && moderateCounty x.county && x.comparableSubsectionGUseVerified &&
    moderateLiens x.firstEligibleModerateLien x.year && x.restrictionYears ≥ 55 && x.certifiedModerateRentHistory

def rentalHistory (x : WelfareHousing) (u : ResidentialUnit) (b : WelfareIncomeBand)
    (federal : Option WelfareLand.UnitHistory) : WelfareLand.UnitHistory :=
  let q := federal.getD ⟨.setAside 0,false,false,false,none,0,false,false,false,false,false,0,0⟩
  {q with annualIncomeNow := u.householdIncome
          receivesFederalCredit := x.receives42
          caPublicAgreementNonCredit := !x.receives42 && x.restriction == .agreement
          qualifyingCommunityTrustLease := x.qualifyingTrustLease402
          initiallyLowerIncomeAtRequiredLien := u.initialIncomeQualifiedOnEntryLien
          remainedStateRentRestricted := u.remainsRentRestricted
          published100PctAMI := b.median
          published140PctAMI := b.increased}

/-- The 2028 sunset in (g)(3)(D) and the continuation language in (g)(2)(A)
require separate treatment. Ask for an assessor determination only for an
over-income unit that would rely on continuation in that fiscal year. -/
def incomeContinuation (x : WelfareHousing) (u : ResidentialUnit) (b : WelfareIncomeBand) :
    Option ContinuedIncome := do
  if !u.initialIncomeQualifiedOnEntryLien || !u.remainsRentRestricted || u.householdIncome ≤ b.lower then
    return .ordinary
  let credit := x.receives42 && WelfareLand.creditWindow (x.year ≥ 2027) x.year
  let trust := x.qualifyingTrustLease402 && 2022 ≤ x.year && x.year ≤ 2027
  let agency := !x.receives42 && x.restriction == .agreement && x.year ≤ 2028
  let limits ← if agency && !trust then agencyIncomeBand b u else some b
  let q := rentalHistory x u limits none
  if !WelfareLand.stateContinue (x.year ≥ 2027) x.year q then return .ordinary
  if x.year == 2028 then
    let accepted ← x.confirmed2028UnitCounting
    if !accepted then return .ordinary
  if credit then return .federalCredit
  if trust then return .communityTrust
  if agency then return .publicAgreement
  return .ordinary


structure HousingUnitTreatment where
  number : Nat
  occupied : Bool
  counts : Bool
  meetsSection50053 : Bool
  continuation : ContinuedIncome
  affidavit25915 : Bool
  assessedUnit : Nat
  limits : Option WelfareIncomeBand
  deriving Repr, DecidableEq, ToJson

def housingUnitTreatment (x : WelfareHousing) (u : ResidentialUnit) : Option HousingUnitTreatment := do
  let affordable := u.rent ≤ applicableWelfareRent u
  let ordinary := HousingUnitTreatment.mk u.number (u.tenancy == .occupied) false false
    .ordinary false u.assignedAssessment none
  if !ordinary.occupied then
    return {ordinary with counts := x.purpose != .senior && availableDueToTurnover u && affordable}
  if x.purpose == .moderateRental && !u.reservedOrDesignated then return ordinary
  let b ← limitsAtLien x.year x.county u
  let assessed := {ordinary with limits := some b}
  if x.purpose == .senior then
    return {assessed with counts := u.householdIncome ≤ b.moderate}
  if x.purpose == .moderateRental then
    let continued := u.initialIncomeQualifiedOnEntryLien && u.remainsRentRestricted && u.householdIncome ≤ b.increased
    return {assessed with counts := affordable && (u.householdIncome ≤ b.moderate || continued)}
  let code ← incomeContinuation x u b
  let lower := u.householdIncome ≤ b.lower || code != .ordinary
  let attest := WelfareLand.evidenceYear (x.year, code == .federalCredit,code == .communityTrust,code == .publicAgreement)
  return {assessed with
    counts := lower && affordable
    meetsSection50053 := lower && u.rent ≤ u.statutoryRent
    continuation := code
    affidavit25915 := lower && affordable && attest}

def moderateRentsObserved (u : ResidentialUnit) : Option Bool :=
  if u.reservedOrDesignated && u.tenancy == .occupied then
    u.moderateTerms.map fun z => initialModerateRent z && permissibleRentChange z u.rent
  else some true

def distinctUnitNumbers (units : List ResidentialUnit) :=
  let ids := units.map (·.number)
  ids.eraseDups.length == ids.length

structure WelfareAward where
  assessedExemption : CountyRatio
  taxableAssessment : CountyRatio
  qualified : Bool
  occupancyRoute : Bool
  capApplies : Bool
  served : Nat
  occupied : Nat
  decisions : List HousingUnitTreatment
  deriving Repr, DecidableEq, ToJson

def awardWelfareValue (x : WelfareHousing) (eligible : Bool) (value : CountyRatio)
    (rows : List HousingUnitTreatment := []) (ninety onlyNinety : Bool := false) : Option WelfareAward := do
  guard (value.2 > 0 && value.1 ≤ value.2*x.assessedPortion)
  let exempt := if eligible then value else (0,1)
  let taxable := countyFraction ((x.assessedPortion+x.excludedCommercialValue)*exempt.2-exempt.1) exempt.2
  return ⟨exempt,taxable,eligible,ninety,eligible && onlyNinety,
    (rows.filter (·.counts)).length,(rows.filter (·.occupied)).length,rows⟩

def lowIncomeShare (x : WelfareHousing) (rows : List HousingUnitTreatment) : Option WelfareAward := do
  let direct := x.owner != .managingNonprofitLP
  let financed := x.financingAndAgreementRents || x.receives42 || (direct && x.caltransDecreeNowSole501c3)
  let occupants := (rows.filter (·.occupied)).length
  let qualified := (rows.filter (·.meetsSection50053)).length
  let units := (rows.filter (·.counts)).length
  let total := rows.length
  let threshold : WelfareLand.PrivateRental :=
    ⟨direct,qualified,occupants,units,total,x.assessedPortion,x.sameOwnerOccupancyOnlyValueUsed⟩
  let ninety := direct && WelfareLand.restricted threshold
  let sole := ninety && !financed
  let amount := x.assessedPortion*units
  guard (!sole || x.sameOwnerOccupancyOnlyValueUsed ≤ 20000000)
  let remaining := (20000000-x.sameOwnerOccupancyOnlyValueUsed)*total
  let value := countyFraction (if sole then min amount remaining else amount) total
  awardWelfareValue x (financed || ninety) value rows ninety sole

def welfareExemption (x : WelfareHousing) : Option WelfareAward := do
  guard (welfareWindow x).isSome
  if !ownerAndUse x then return ← awardWelfareValue x false (0,1)
  let rental := x.purpose == .lowerRental || x.purpose == .moderateRental
  if rental && !(documentedRestriction x && x.savingsCertifiedForAffordability) then
    return ← awardWelfareValue x false (0,1)
  if x.purpose == .moderateRental && !moderateHousingProject x then
    return ← awardWelfareValue x false (0,1)
  if x.purpose == .senior && x.federal202231236811 && x.specialServices then
    return ← awardWelfareValue x true (x.assessedPortion,1)
  if x.purpose == .senior || rental then
    guard (!x.units.isEmpty && distinctUnitNumbers x.units)
    let rows ← x.units.mapM (housingUnitTreatment x)
    if x.purpose == .senior then
      let occupants := (rows.filter (·.occupied)).length
      let serving := (rows.filter (·.counts)).length
      guard (occupants > 0)
      return ← awardWelfareValue x (serving > 0) (countyFraction (serving*x.assessedPortion) occupants) rows
    if x.purpose == .moderateRental then
      guard ((x.units.map (·.assignedAssessment)).sum ≤ x.assessedPortion)
      let rentChecks ← x.units.mapM moderateRentsObserved
      let value := ((rows.filter (·.counts)).map (·.assessedUnit)).sum
      return ← awardWelfareValue x (rentChecks.all id) (value,1) rows
    return ← lowIncomeShare x rows
  let amount := match x.purpose with
    | .shelter => x.shelter50800Value
    | .employee => x.necessaryEmployeeHousingValue
    | _ => x.assessedPortion
  awardWelfareValue x (amount > 0) (amount,1)

/-- Recompute the equal-size 40/60 single-building example through §42.
The two calculations must agree on the state assessment and the number of units. -/
def regularHousingCredit (x : WelfareHousing) (w : WelfareAward) : Option WelfareLand.Shares := do
  guard (w.qualified && x.year == 2025 && x.purpose == .lowerRental && x.receives42)
  let fed ← x.federal
  let u ← x.units.find? (·.number == x.federalUnitNumber)
  let treatment ← w.decisions.find? (·.number == u.number)
  let b ← treatment.limits
  guard (fed.equalSizeUnits == x.units.length && u.tenancy == .occupied &&
    w.assessedExemption.2 == 1 && u.householdIncome > b.lower)
  let other := w.served - (if treatment.counts then 1 else 0)
  let q := rentalHistory x u b (some fed.tenant)
  let building := {fed with
    tenant := q, otherStateQualifying := other,
    residentialValue := x.assessedPortion, nonexemptOtherValue := x.excludedCommercialValue}
  let shares ← (WelfareLand.increase building).toOption
  guard (shares.onStateExemption == treatment.counts && shares.localExemptionDollars == w.assessedExemption.1)
  return shares

structure WelfareTaxDecision where
  window : Option WelfareWindow
  ownerEligible : Bool
  award : Option WelfareAward
  ordinary42 : Option WelfareLand.Shares
  deriving Repr, DecidableEq, ToJson

def welfareTaxDecision (x : WelfareHousing) : WelfareTaxDecision :=
  let award := welfareExemption x
  ⟨welfareWindow x, ownerAndUse x, award, award.bind (regularHousingCredit x)⟩

def applyWelfareTaxDecision (x : WelfareHousing) := some (welfareTaxDecision x)


def ordinaryWelfareUnit (n income : Nat) : ResidentialUnit :=
  {number := n, members := 4, householdIncome := income, statutoryRent := 1800, rent := 1500,
   initialIncomeQualifiedOnEntryLien := true, remainsRentRestricted := true}

def incomeLimitedBuilding (income : Nat) : WelfareHousing :=
  let prior := WelfareLand.tenants income true
  {year := 2025, county := "San Francisco", verifiedEarlier214 := true,
   organization := {entity := some nonprofitCenter}, purpose := .lowerRental, assessedPortion := 2000000,
   excludedCommercialValue := 500000, receives42 := true, restriction := .recordedDeed,
   continuousRestrictionCertified := true, savingsCertifiedForAffordability := true,
   federalUnitNumber := 1, federal := some {prior with tenant := {prior.tenant with test := .setAside 110000}},
   units := ordinaryWelfareUnit 1 income :: (List.range 9).map fun n =>
     ordinaryWelfareUnit (n+2) (if n < 7 then 80000 else 300000)}

def residentialMeritExample : WelfareHousing :=
  {incomeLimitedBuilding 130000 with year := 2026, decision := ⟨2026,9,29⟩, federal := none}

def limitedPrivateOwner (income : Nat) : WelfareHousing :=
  {incomeLimitedBuilding 80000 with
   receives42 := false, federal := none,
   sameOwnerOccupancyOnlyValueUsed := 19000000, units :=
     ordinaryWelfareUnit 1 income :: (List.range 9).map fun n =>
       ordinaryWelfareUnit (n+2) (if n < 8 then 100000 else 200000)}

def moderateRentBuilding (rent : Nat) : WelfareHousing :=
  {residentialMeritExample with
   year := 2027, decision := ⟨2027,1,1⟩,
   purpose := .moderateRental, receives42 := false, comparableSubsectionGUseVerified := true,
   restrictionYears := 55, certifiedModerateRentHistory := true, firstEligibleModerateLien := 2027,
   newUnitsOrConversion := some ⟨2027,1,1⟩,
   units := [{ordinaryWelfareUnit 1 220000 with
      rent := rent, statutoryRent := 2200,
      assignedAssessment := 1300000, reservedOrDesignated := true,
      moderateTerms := some {initial := rent, smallAreaFairMarket := 2000, affordableToModerate := 2200}},
      ordinaryWelfareUnit 2 100000]}

theorem boe_corrected_median_and_missing_size :
    (welfareIncomeLimits 2026 "El Dorado" 4).map (·.median) = some 128625 ∧
    welfareIncomeLimits 2025 "Humboldt" 9 = none ∧
    ((welfareIncomeLimits 2025 "Humboldt" 5).bind
      (fun b => agencyIncomeBand b (ordinaryWelfareUnit 1 80000))) = none := by decide +kernel

theorem september_and_january_housing :
    welfareWindow {residentialMeritExample with decision := ⟨2026,9,28⟩, verifiedEarlier214 := false} = none ∧
    welfareWindow residentialMeritExample = some .fall2026 ∧
    welfareWindow (moderateRentBuilding 1800) = some .january2027 := by decide +kernel

theorem welfare_and_federal_income_limits_diverge :
    (welfareTaxDecision (incomeLimitedBuilding 274138)).ordinary42.map
      (fun z => (z.onFederalCredit,z.localExemptionDollars,z.federalRegularYearBeforeRecapture)) =
        some (false,1600000,75600) ∧
    (welfareTaxDecision (incomeLimitedBuilding 274139)).ordinary42.map
      (·.localExemptionDollars) = some 1400000 := by decide +kernel

theorem ninety_percent_qualifies_subject_to_aggregate_cap :
    (welfareExemption (limitedPrivateOwner 156650)).map (·.assessedExemption) = some (1000000,1) ∧
    (welfareExemption (limitedPrivateOwner 156651)).map (·.assessedExemption) = some (0,1) :=
  by decide +kernel

theorem moderate_initial_tenth_and_fifteenth_lien :
    (welfareExemption (moderateRentBuilding 1800)).map (·.assessedExemption) = some (1300000,1) ∧
    (welfareExemption (moderateRentBuilding 1801)).map (·.assessedExemption) = some (0,1) ∧
    moderateLiens 2027 2041 = true ∧ moderateLiens 2027 2042 = false := by decide +kernel

theorem moderate_rent_growth_limit :
    let terms : ModerateRents := ⟨900,1000,1500,some 950,100000,102000⟩
    permissibleRentChange terms 969 = true ∧ permissibleRentChange terms 970 = false :=
  by decide +kernel


def housingTerms (successor : Bool) (x : WelfareHousing) : TradeRows :=
  let v := welfareTaxDecision x
  let org := welfareOrganization x
  let o := org.entity.orElse fun _ => org.mixed.map (·.ordinaryEntitlement)
  let ok (b : Bool) := traceIf b "Welfare exemption condition"
  let y := x.year
  let g := x.purpose == .lowerRental
  let h := x.purpose == .moderateRental
  let eligible := v.award.any (·.qualified)
  let award (b : Bool) := fractionProjection (v.award.filter fun _ => b) (fun t => (t.assessedExemption.1,t.assessedExemption.2))
  let fund (k : SecondaryUse) := x.otherActivities.any (fun p => ignoredActivity p && p.activity == k)
  let a := fund .ownerFundraising || fund .otherFundraising
  let earned := x.otherActivities.any (fun p => p.activity == .ownerFundraising || p.activity == .otherFundraising)
  let rows := (v.award.map (·.decisions)).getD []
  let continuing (p : ContinuedIncome) := (rows.filter fun z => z.counts && z.continuation == p).length
  let n := (v.award.map (·.served)).getD 0
  let site := x.newUnitsOrConversion.filter (fun _ => eligibleModerateConstruction x)
  let moderate := x.units.filter (fun u => u.tenancy == .occupied && u.reservedOrDesignated)
  let occupied := rows.any (·.occupied)
  let terms := x.restriction != .otherLegal && x.restriction != .none
  let senior := x.purpose == .senior
  let credits := WelfareLand.creditWindow successor y
  let equityPartner := x.owner == .managingNonprofitLP
  let complete := v.award.isSome

  [[award eligible, checkIf (!complete) "Establish applicable year, income limits and complete tenancy facts"],
   [ok (o.any (fun u => u.notForProfitIndependently || WelfareLand.hospitalSafe u))],
   [ok (o.any (·.noPrivateInurement))],
   [ok (o.any (·.necessaryActualUseAfterDisregards))],
   [ok a],
   [ok (fund .ownerFundraising)],
   [ok (fund .otherFundraising)],
   [ok earned],
   [ok (earned && x.otherActivities.any (·.intermittentIncidental))],
   [traceIf earned "Solicitation or anticipated exchange"],
   [ok (earned && x.otherActivities.all (·.certificatesFiled))],
   [ok (fund .meeting)],
   [traceIf (a || fund .meeting) "Constitutional scope governs"],
   [ok (o.any (·.noForbiddenBenefit))],
   [ok (o.any (·.noForbiddenSocialOrFraternalUse))],
   [ok ((assessNonprofitUse org).dedicated && o.any (fun u => u.properDissolutionExceptPossibleReversion && WelfareLand.reverter u))],
   [ok (o.any (fun u => u.scientific && (u.medicalResearch || u.congressionalCharter) && u.researchObjectivesBenefitCommunity))],
   [traceIf v.ownerEligible "Cumulative statutory authority. College extension limited to subdivision (e)"],
   [award (x.purpose == .school)],
   [award (x.purpose == .nursery)],
   [award (x.purpose == .educationalFM || x.purpose == .educationalTV)],
   [award (x.purpose == .college)],
   [ok (x.owner == .college203 && x.collegeArticlesDedicate)],
   [ok (x.owner == .college203 && x.collegeDistributionProper)],
   [award (senior && x.federal202231236811 && x.specialServices)],
   [traceIf senior "1984 clarification alone creates no duty to refund earlier fiscal years"],
   [award (senior && !(x.federal202231236811 && x.specialServices))],
   [countIf (senior && occupied) n],
   [award g],
   [ok (g && x.financingAndAgreementRents)],
   [ok (g && x.receives42), cashProjection v.ordinary42 (·.federalRegularYearBeforeRecapture)],
   [ok (v.award.any (·.occupancyRoute)), valueIf (v.award.any (·.capApplies)) (20000000-x.sameOwnerOccupancyOnlyValueUsed : Nat)],
   [ok (g && !equityPartner && x.caltransDecreeNowSole501c3)],
   [traceIf (g && equityPartner) "Caltrans ownership ground unavailable"],
   [ok (g && documentedRestriction x && x.savingsCertifiedForAffordability)],
   [ok (g && documentedRestriction x && y ≥ 2000)],
   [ok (g && equityPartner && x.continuousRestrictionCertified && terms)],
   [countIf (g && x.receives42 && credits) (continuing .federalCredit)],
   [ok (g && credits)],
   [countIf (g && !x.receives42 && x.restriction == .agreement) (continuing .publicAgreement)],
   [ok (g && 2024 ≤ y && y ≤ 2028)],
   [countIf (g && x.qualifyingTrustLease402) (continuing .communityTrust)],
   [ok (g && 2022 ≤ y && y ≤ 2027)],
   [ok (g && x.savingsCertifiedForAffordability)],
   [ok g],
   [ok (g && x.qualifyingTrustLease402)],
   [traceIf (g && occupied) "Compare household size and income with county limits under HSC 50079.5"],
   [valueIf g x.excludedCommercialValue],
   [countIf (g && complete) (n-continuing .federalCredit-continuing .publicAgreement-continuing .communityTrust)],
   [countIf (g && 2018 ≤ y && y ≤ 2027) (continuing .federalCredit+continuing .publicAgreement+continuing .communityTrust)],
   [ok (g && 2018 ≤ y && y ≤ 2027), checkIf (g && y == 2028 && !complete) "Resolve the continuation and unit-count sunsets"],
   [countIf (g && 2022 ≤ y && y ≤ 2027) (continuing .communityTrust)],
   [ok (g && 2022 ≤ y && y ≤ 2027)],
   [award h],
   [ok (h && x.comparableSubsectionGUseVerified)],
   [ok (h && documentedRestriction x && x.certifiedModerateRentHistory && x.savingsCertifiedForAffordability)],
   [ok (h && documentedRestriction x && x.restrictionYears ≥ 55)],
   [ok (h && moderate.any (fun u => u.initialIncomeQualifiedOnEntryLien && u.remainsRentRestricted && (limitsAtLien y x.county u).any (fun b => b.moderate < u.householdIncome && u.householdIncome ≤ b.increased)))],
   [ok (h && equityPartner && terms)],
   [ok (h && moderate.all (fun u => u.moderateTerms.any initialModerateRent))],
   [ok (h && moderate.all (fun u => u.moderateTerms.any (fun z => permissibleRentChange z u.rent)))],
   [ok (h && moderate.any (fun u => u.moderateTerms.any (fun z => z.smallAreaFairMarket ≤ z.affordableToModerate && initialModerateRent z)))],
   [ok (h && x.savingsCertifiedForAffordability)],
   [ok (h && site.isSome && moderateCounty x.county)],
   [dateIf (h && site.isSome) (site.getD ⟨2027,1,1⟩)],
   [ok (h && moderateCounty x.county)],
   [ok h],
   [traceIf (h && occupied) "Use applicable HSC 50093 income limit"],
   [valueIf h x.excludedCommercialValue],
   [countIf (h && complete) n],
   [countIf (h && moderateLiens x.firstEligibleModerateLien y) (x.firstEligibleModerateLien+14)],
   [traceIf h "Other severable provisions and applications survive"],
   [award (x.purpose == .shelter)],
   [valueIf (x.purpose == .shelter) x.shelter50800Value],
   [award (x.purpose == .employee)],
   [award (x.purpose == .educationalCommunity && x.communityEducationBeyondShareholders)],
   [traceIf (x.owner == .qualifiedLLC) "Apply Board ownership, organization and operation rules"],
   [ok (y ≥ 2005)],
   [ok (y ≥ 2017)],
   [ok (y ≥ 2019)],
   [traceIf true "State Board of Equalization administers except where responsibility goes to the county assessor"]]

def projectedWelfare (successor : Bool) (x : WelfareHousing) : TradeRows :=
  let version := if successor then WelfareWindow.january2027 else WelfareWindow.fall2026
  let applicable :=  welfareWindow x == some version
  (housingTerms successor x).map fun claims => claims.map fun term =>
    if applicable then term else checkIf true "Use the section in effect for the lien and decision dates"

def rentalWelfare214ARows := projectedWelfare false
def rentalWelfare214BRows := projectedWelfare true

def welfareHousingCalcRule (k : String) (x : WelfareHousing) : Option (Resolution WelfareTaxDecision) := do
  guard (["CA:214@RTC214.20267781","CA:214@RTC214.20267781.5"].contains k)
  let r ← applyWelfareTaxDecision x
  return .onlyWhen true r r

theorem welfareHousingCalc_exact (k : String) (x : WelfareHousing) (r : WelfareTaxDecision) :
    resolve (welfareHousingCalcRule k) x = some r ↔ permits (welfareHousingCalcRule k) x r :=
  prescribed_effect _ _ _

inductive WelfareHousingQuestion where
  | rentalWelfare214A (facts : WelfareHousing)
  | rentalWelfare214B (facts : WelfareHousing)
  deriving Repr, ToJson, FromJson

def welfareHousingPlan : WelfareHousingQuestion → Plan TradeEffect
  | .rentalWelfare214A x => ⟨"CA:214@RTC214.20267781",rentalWelfare214ARows x⟩
  | .rentalWelfare214B x => ⟨"CA:214@RTC214.20267781.5",rentalWelfare214BRows x⟩

abbrev welfareHousingRule := readPlan welfareHousingPlan
theorem welfareHousing_cases (k : String) (x : WelfareHousingQuestion) (v : Judgments TradeEffect) :
    resolve (welfareHousingRule k) x = some v ↔ permits (welfareHousingRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
