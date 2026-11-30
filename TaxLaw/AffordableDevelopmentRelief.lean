import TaxLaw.MarketEntries
import TaxLaw.WelfareOwnerAndUses
import TaxLaw.HousingLimits
import TaxLaw.UnitaryUtilityAllocation

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
inductive TrustDwelling where
  | singleFamily | multifamilyOwner | cooperative | rental
  deriving Repr, DecidableEq, ToJson, FromJson

structure NewBuyer where
  mortgage : California.Date := ⟨2025,1,1⟩
  lastHeldPrimary : Option California.Date := none
  priceFair : Nat := 0
  downpayment : Nat := 0
  familyGross : Nat := 0
  housingCost : Nat := 0
  ownsPrimaryNow : Bool := false
  lowIncome2022 : Bool := false
  ownerOccupied : Bool := false
  deriving Repr, ToJson, FromJson

def firstHomeBuyer (b : NewBuyer) :=
  !b.ownsPrimaryNow && b.mortgage.valid &&
    b.lastHeldPrimary.all (fun d => d.valid && (Procedure.months d 36).stamp < b.mortgage.stamp)

def fivePctDown (b : NewBuyer) := decide (20*b.downpayment ≤ b.priceFair)

def affordableFamilyCost (b : NewBuyer) := decide (10*b.housingCost ≤ 3*b.familyGross)

def verifiedNewBuyer (b : NewBuyer) :=
  firstHomeBuyer b && b.lowIncome2022 && b.ownerOccupied && fivePctDown b && affordableFamilyCost b

structure SaleDevelopment where
  agreedYears : Nat := 0
  totalMeasure : Nat := 0
  proposedMeasure : Nat := 0
  builtMeasure : Nat := 0
  buildingOrRehabilitationPrimary : Bool := false
  atCostToLowIncome : Bool := false
  interestFree : Bool := false
  nondiscriminatory : Bool := false
  recordedLocalAgreement : Bool := false
  requireLowFirstOwner : Bool := false
  requireFivePctMaximum : Bool := false
  requireAffordable : Bool := false
  officerSworn : Bool := false
  annualAuditConditionsMet : Bool := false
  previouslyOpenSpace : Bool := false
  deriving Repr, ToJson, FromJson

structure LandTrustResidence where
  kind : TrustDwelling := .singleFamily
  communityTrust402 : Bool := false
  developmentIntended : Bool := false
  lowOrModerateForOwners : Bool := false
  lowerIncomeForRental : Bool := false
  allNonManagerRentalAffordable : Bool := false
  restrictionsMeetApplicableStandard : Bool := false
  filedCopy : Bool := false
  reportedIndicators : Bool := false
  recorded : Option California.Date := none
  unitsCreated : Nat := 0
  deriving Repr, ToJson, FromJson

structure InLieuCharge where
  contract : California.Date := ⟨2025,1,1⟩
  levied : California.Date := ⟨2025,1,1⟩
  outstanding : Nat := 0
  paidBefore2015 : Nat := 0
  enumeratedLocalGovernment : Bool := false
  permittedFundedOrAuthorizedBonds : Bool := false
  eligible214g : Bool := false
  taxRevenueCompensation : Bool := false
  assessmentBasedOnPayments : Bool := false
  deriving Repr, ToJson, FromJson

def isObligatoryPILOT (p : InLieuCharge) :=
  p.contract.valid && WelfareLand.agreement (p.enumeratedLocalGovernment && p.permittedFundedOrAuthorizedBonds)
    p.eligible214g p.taxRevenueCompensation

structure ExcessHousingAssessment where
  claim : California.Date := ⟨2025,1,1⟩
  levied : California.Date := ⟨2025,1,1⟩
  excessTaxDollars : Nat := 0
  priorAllowedTax : Nat := 0
  excessAssessedDollars : Nat := 0
  previouslyExemptAssessment : Nat := 0
  uniformTaxRatePPM : Nat := 0
  associatedInterestPenaltiesAllocated : Nat := 0
  outstandingOrProposedEscape : Bool := false
  eligibleRentalSolelyByOccupancy : Bool := false
  qualifiedOwnerPartialExemption : Bool := false
  prohibitedPartnership : Bool := false
  caltransConsentEligible : Bool := false
  nonprofitThen : Bool := false
  restrictionThen : Bool := false
  savingsToRentThen : Bool := false
  ownerCertifiedThen : Bool := false
  deriving Repr, ToJson, FromJson

structure OldHousingRelief where
  taxedYears : Nat
  canceledValue : Nat
  canceledOrBarredTax : Nat
  relatedCharges : Nat
  deriving Repr, DecidableEq, ToJson

def formerLimitRelief (atDate : California.Date) (x : ExcessHousingAssessment) : Option OldHousingRelief := do
  guard (atDate.valid && x.levied.valid && x.levied.stamp ≤ atDate.stamp && x.outstandingOrProposedEscape)
  if x.caltransConsentEligible && x.ownerCertifiedThen && x.nonprofitThen && x.restrictionThen &&
      x.savingsToRentThen && atDate.stamp ≥ 20080928 && x.levied.year ≥ 2002 && x.levied.year < 2009 then
    return ⟨2002,0,x.excessTaxDollars,x.associatedInterestPenaltiesAllocated⟩
  guard (x.claim.valid && x.claim.stamp ≤ atDate.stamp && x.eligibleRentalSolelyByOccupancy &&
    x.qualifiedOwnerPartialExemption && !x.prohibitedPartnership)
  if atDate.year ≥ 2017 && x.claim.year ≥ 2013 && x.claim.year < 2017 then
    let tax := WelfareLand.oldCap 2013 2017 100000 x.levied true x.excessTaxDollars x.priorAllowedTax
    return ⟨2013,0,tax,if tax > 0 then x.associatedInterestPenaltiesAllocated else 0⟩
  guard (atDate.year ≥ 2019 && x.claim.year ≥ 2017 && x.claim.year < 2019)
  let v := WelfareLand.oldCap 2017 2019 20000000 x.levied true x.excessAssessedDollars x.previouslyExemptAssessment
  let tax := min x.excessTaxDollars (California.ppm v x.uniformTaxRatePPM)
  return ⟨2017,v,tax,if tax > 0 then x.associatedInterestPenaltiesAllocated else 0⟩

structure AffordableDevelopmentFacts where
  purchased : California.Date := ⟨2025,1,1⟩
  decision : California.Date := ⟨2025,1,1⟩
  lienYear : Nat := 2025
  assessedValue : Nat := 0
  exemptYearsTax : Nat := 0
  completedAbidingAgreement : Bool := false
  abandoned : Bool := false
  previouslyGranted : Bool := false
  vacantHeld : Bool := false
  siteProperlyDevelopedOrUnderwayOnDeadline : Bool := false
  org : Option NonprofitAssetFacts := none
  buyer : Option NewBuyer := none
  salePlan : Option SaleDevelopment := none
  trust : Option LandTrustResidence := none
  agreement : Option InLieuCharge := none
  excess : Option ExcessHousingAssessment := none
  started : Option California.Date := none
  deriving Repr, FromJson, ToJson

structure DevelopmentDecision where
  qualified : Bool
  interestFreeRoute : Bool
  firstBuyer : Option Bool
  saleLimited : Option CountyRatio
  saleEscape : Option CountyRatio
  saleDeadline : Option California.Date
  saleDefaultTax : Option Nat
  trustDeadline : Option California.Date
  trustDefaultTax : Option Nat
  eligibleTrustLien : Bool
  restrictionTimely : Bool
  residentsQualified : Bool
  trustExemptValue : Option Nat
  rentalTo214 : Bool
  pilot : Bool
  voidPilot : Bool
  affordabilityPresumed : Bool
  cancelOnPilot : Option Nat
  refundOnPilot : Option Nat
  noEscapeOnPayments : Bool
  historical : Option OldHousingRelief
  deriving Repr, DecidableEq, ToJson

def exemptDevelopment (x : AffordableDevelopmentFacts) : DevelopmentDecision :=
  let cutoff := if x.decision.stamp ≥ 20260930 then 2032 else 2027
  let dates := x.decision.valid && x.purchased.valid && x.purchased.stamp ≤ x.decision.stamp
  let held := dates && x.purchased.stamp ≤ x.lienYear*10000+101
  let qualified := x.org.any fun o => (assessNonprofitUse {o with fiscal := x.lienYear, decision := x.decision}).qualified
  let sale := x.salePlan.filter fun q => held && qualified && !x.abandoned &&
    q.buildingOrRehabilitationPrimary && !(q.previouslyOpenSpace && x.vacantHeld)
  let zero := sale.any fun z => x.lienYear ≥ 2000 && z.atCostToLowIncome && z.interestFree && z.nondiscriminatory
  let buyer := x.buyer.map verifiedNewBuyer
  let recorded := sale.filter fun z => x.lienYear ≥ 2023 && x.lienYear < 2028 &&
    (!x.completedAbidingAgreement || buyer.all id) &&
    z.recordedLocalAgreement && z.agreedYears ≥ 45 && z.requireLowFirstOwner &&
    z.requireFivePctMaximum && z.requireAffordable && z.officerSworn && z.annualAuditConditionsMet &&
    z.totalMeasure > 0 && z.proposedMeasure ≤ z.totalMeasure && z.builtMeasure ≤ z.totalMeasure
  let exempt := recorded.map fun z =>
    let measure := if x.completedAbidingAgreement then z.builtMeasure else z.proposedMeasure
    countyFraction (x.assessedValue*measure) z.totalMeasure
  let escape := (x.salePlan.filter fun z => x.decision.year < 2034 && x.previouslyGranted && z.totalMeasure > 0 &&
    z.proposedMeasure ≤ z.totalMeasure && z.builtMeasure ≤ z.totalMeasure).map fun z =>
      let short := WelfareLand.recaptureValue x.abandoned x.completedAbidingAgreement z.proposedMeasure z.builtMeasure
      countyFraction (x.assessedValue*short) z.totalMeasure
  let saleBy := if x.salePlan.isSome && dates then WelfareLand.developBy false x.purchased else none
  let trustBy := if x.trust.isSome && dates && x.purchased.year < cutoff then WelfareLand.developBy true x.purchased else none
  let defaulted := fun (deadline : Option California.Date) =>
    deadline.any fun d => d.stamp < x.decision.stamp && !x.siteProperlyDevelopedOrUnderwayOnDeadline && x.previouslyGranted
  let old := x.purchased.year < 2022
  let annual := held && x.purchased.year < cutoff && (if old then 2020 ≤ x.lienYear && x.lienYear < 2027
    else x.purchased.year < x.lienYear && x.lienYear ≤ x.purchased.year+5)
  let restrictionBy := California.Date.mk (x.purchased.year+1) 1 1
  let timely := x.trust.any fun t => t.restrictionsMeetApplicableStandard && t.filedCopy &&
    t.recorded.any (fun d => d.valid && d.stamp ≤ restrictionBy.stamp && d.stamp ≤ x.decision.stamp)
  let rental := x.trust.any (·.kind == .rental)
  let residents := x.trust.any fun t => if rental then t.lowerIncomeForRental && t.allNonManagerRentalAffordable
    else t.lowOrModerateForOwners
  let began := x.started.any (fun d => d.valid && d.stamp ≤ x.lienYear*10000+101 && d.stamp ≤ x.decision.stamp)
  let trust := held && qualified && timely && residents && !x.abandoned &&
    x.trust.any (fun t => t.communityTrust402 && t.developmentIntended)
  let transitioned := trust && rental && began && (annual || x.previouslyGranted)
  let pilot := (x.agreement.filter fun a => x.decision.valid && x.decision.year ≥ 2015 &&
    a.contract.stamp ≤ x.decision.stamp && isObligatoryPILOT a)
  let voided := pilot.any fun p => WelfareLand.voidAgreement (true,p.contract)
  let affordable := pilot.any fun p => WelfareLand.oldAgreementPresumption (true,p.contract)
  let refundable := pilot.filter fun p => p.levied.valid && p.levied.stamp ≥ p.contract.stamp &&
    p.levied.year ≥ 2012 && p.levied.year < 2015 && p.assessmentBasedOnPayments
  { qualified := qualified
    interestFreeRoute := zero
    firstBuyer := buyer
    saleLimited := exempt
    saleEscape := escape
    saleDeadline := saleBy
    saleDefaultTax := if defaulted saleBy && x.decision.year < 2034 then some x.exemptYearsTax else none
    trustDeadline := trustBy
    trustDefaultTax := if defaulted trustBy then some x.exemptYearsTax else none
    eligibleTrustLien := annual && x.trust.isSome
    restrictionTimely := timely
    residentsQualified := residents
    trustExemptValue := if trust && annual && !transitioned then some x.assessedValue else none
    rentalTo214 := transitioned
    pilot := pilot.isSome
    voidPilot := voided
    affordabilityPresumed := affordable
    cancelOnPilot := refundable.map (·.outstanding)
    refundOnPilot := refundable.map (·.paidBefore2015)
    noEscapeOnPayments := pilot.any (·.assessmentBasedOnPayments)
    historical := x.excess.bind (formerLimitRelief x.decision) }

def applyExemptDevelopment (x : AffordableDevelopmentFacts) := some (exemptDevelopment x)
def communityDevelopment (bought lien : Nat) : AffordableDevelopmentFacts :=
  {purchased := ⟨bought,6,5⟩, decision := ⟨lien,2,1⟩, lienYear := lien, assessedValue := 1100000,
   org := some {entity := some nonprofitCenter}, trust := some {
     communityTrust402 := true, developmentIntended := true, lowOrModerateForOwners := true,
     restrictionsMeetApplicableStandard := true, filedCopy := true, recorded := some ⟨bought,6,28⟩}}

def pilotHistory (year : Nat) : AffordableDevelopmentFacts :=
  {agreement := some ⟨⟨year,1,1⟩,⟨2014,5,1⟩,1100,900,true,true,true,true,true⟩}

def excessCase (year : Nat) : AffordableDevelopmentFacts :=
  {excess := some {
     claim := ⟨year,4,1⟩, levied := ⟨year,7,1⟩, excessTaxDollars := 120000,
     priorAllowedTax := 30000, excessAssessedDollars := 12000000, previouslyExemptAssessment := 10000000,
     uniformTaxRatePPM := 10000, eligibleRentalSolelyByOccupancy := true, outstandingOrProposedEscape := true,
     qualifiedOwnerPartialExemption := true, caltransConsentEligible := year == 2005,
     nonprofitThen := true, restrictionThen := true, savingsToRentThen := true, ownerCertifiedThen := true}}

def buildingForBuyers : AffordableDevelopmentFacts :=
  {purchased := ⟨2023,8,15⟩, decision := ⟨2025,5,1⟩, assessedValue := 10000000, org := some {entity := some nonprofitCenter},
   buyer := some ⟨⟨2025,4,1⟩,none,480000,24000,72000,21600,false,true,true⟩,
   salePlan := some ⟨45,10,6,5,true,true,false,true,true,true,true,true,true,true,false⟩,
   completedAbidingAgreement := true, previouslyGranted := true}

theorem trust_continues_after_repeal :
    (exemptDevelopment (communityDevelopment 2031 2036)).trustExemptValue = some 1100000 ∧
    (exemptDevelopment (communityDevelopment 2031 2037)).trustExemptValue = none ∧
    (exemptDevelopment (communityDevelopment 2021 2027)).trustExemptValue = none := by decide +kernel

theorem mixed_project_recaptured :
    (exemptDevelopment buildingForBuyers).firstBuyer = some true ∧
    (exemptDevelopment buildingForBuyers).saleLimited = some (5000000,1) ∧
    (exemptDevelopment buildingForBuyers).saleEscape = some (1000000,1) := by decide +kernel

theorem historical_limits_change_units :
    (exemptDevelopment (excessCase 2016)).historical.map (·.canceledOrBarredTax) = some 70000 ∧
    (exemptDevelopment (excessCase 2017)).historical.map (·.canceledOrBarredTax) = some 100000 ∧
    (exemptDevelopment (pilotHistory 2014)).refundOnPilot = some 900 ∧
    (exemptDevelopment (pilotHistory 2015)).voidPilot = true := by decide +kernel
def affordableSite214_06ARows (x : AffordableDevelopmentFacts) : TradeRows :=
  let v := exemptDevelopment x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok v.voidPilot],
   [traceIf v.pilot "No inference as to prior law"]]

def affordableSite214_06BRows (x : AffordableDevelopmentFacts) : TradeRows :=
  let v := exemptDevelopment x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok v.voidPilot],
   [traceIf v.pilot "No inference as to prior law"]]

def affordableSite214_07Rows (x : AffordableDevelopmentFacts) : TradeRows :=
  let v := exemptDevelopment x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok v.affordabilityPresumed],
   [traceIf v.pilot "No inference as to prior law"]]

def affordableSite214_08Rows (x : AffordableDevelopmentFacts) : TradeRows :=
  let v := exemptDevelopment x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok v.pilot],
   [cashProjection v.cancelOnPilot Int.ofNat, cashProjection v.refundOnPilot Int.ofNat],
   [ok v.noEscapeOnPayments],
   [traceIf v.pilot "No inference as to prior law"]]

def affordableSite214_09Rows (x : AffordableDevelopmentFacts) : TradeRows :=
  let v := exemptDevelopment x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok v.pilot],
   [ok (x.agreement.any (fun z => z.enumeratedLocalGovernment && z.permittedFundedOrAuthorizedBonds))],
   [ok (x.agreement.any (fun z => z.eligible214g))],
   [ok (x.agreement.any (fun z => isObligatoryPILOT z))]]

def affordableSite214_15Rows (x : AffordableDevelopmentFacts) : TradeRows :=
  let v := exemptDevelopment x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let vacant := x.vacantHeld && x.salePlan.any (!·.previouslyOpenSpace)

  [[val v.interestFreeRoute x.assessedValue],
   [ok (v.interestFreeRoute && vacant)],
   [ok (x.salePlan.any (fun z => z.buildingOrRehabilitationPrimary))],
   [ok (x.salePlan.any (fun z => z.buildingOrRehabilitationPrimary))],
   [traceIf (vacant && v.interestFreeRoute) "Holding for the stipulated future uses counts"],
   [traceIf (vacant && v.interestFreeRoute) "Holding for the stipulated future uses counts"]]

def affordableSite214_15_1Rows (x : AffordableDevelopmentFacts) : TradeRows :=
  let v := exemptDevelopment x
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let vacant := x.vacantHeld && x.salePlan.any (!·.previouslyOpenSpace)
  let salePart := fractionProjection v.saleLimited (fun (n,d) => (n,d))
  let escape := fractionProjection v.saleEscape (fun (n,d) => (n,d))

  [[salePart],
   [ok (x.salePlan.any (fun z => z.requireLowFirstOwner))],
   [ok (x.buyer.any (fun z => fivePctDown z))],
   [ok (x.buyer.any (fun z => affordableFamilyCost z))],
   [salePart],
   [salePart],
   [escape],
   [ok x.abandoned],
   [ok x.completedAbidingAgreement, escape],
   [ok (vacant && v.saleLimited.isSome)],
   [ok (x.salePlan.any (fun z => z.buildingOrRehabilitationPrimary))],
   [ok (x.salePlan.any (fun z => z.buildingOrRehabilitationPrimary))],
   [traceIf (vacant && v.saleLimited.isSome) "Holding for future construction may qualify"],
   [traceIf (vacant && v.saleLimited.isSome) "Holding for future construction may qualify"],
   [ok x.buyer.isSome],
   [ok x.abandoned],
   [ok (x.buyer.any (fun z => affordableFamilyCost z))],
   [ok (x.buyer.any (fun z => firstHomeBuyer z))],
   [ok (x.buyer.any (fun z => z.lowIncome2022))],
   [ok (x.salePlan.any (fun z => z.annualAuditConditionsMet))],
   [ok (x.salePlan.any (fun z => z.officerSworn))],
   [cashProjection v.saleDefaultTax (fun z => z)],
   [day (v.saleDeadline.filter fun _ => x.purchased.year < 2023)],
   [day (v.saleDeadline.filter fun _ => x.purchased.year ≥ 2023)],
   [traceIf v.saleDefaultTax.isSome "Notify assessor of construction default"],
   [ok (x.lienYear ≥ 2023 && x.lienYear < 2028)],
   [ok (x.decision.year < 2034)]]

def affordableSite214_16Rows (x : AffordableDevelopmentFacts) : TradeRows :=
  let v := exemptDevelopment x
  let ok (b : Bool) := traceIf b "Applicable"
  let cancel (valid : Bool) := cashProjection (v.historical.filter fun _ => valid) (fun z => z.canceledOrBarredTax+z.relatedCharges)

  [[cancel (v.historical.any (·.taxedYears == 2002))],
   [ok (x.excess.any (fun z => z.nonprofitThen))],
   [ok (x.excess.any (fun z => z.restrictionThen))],
   [ok (x.excess.any (fun z => z.savingsToRentThen))],
   [ok (x.excess.any (fun z => z.restrictionThen))]]

def affordableSite214_17Rows (x : AffordableDevelopmentFacts) : TradeRows :=
  let v := exemptDevelopment x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let old := v.historical.any (·.taxedYears == 2013)
  let cancel (valid : Bool) := cashProjection (v.historical.filter fun _ => valid) (fun z => z.canceledOrBarredTax+z.relatedCharges)

  [[ok old],
   [traceIf old "Prior statutory ceiling"],
   [ok (x.excess.any (fun z => z.eligibleRentalSolelyByOccupancy))],
   [ok (x.excess.any (fun z => z.prohibitedPartnership))],
   [ok (x.excess.any (fun z => z.qualifiedOwnerPartialExemption))],
   [ok (x.excess.any (fun z => z.qualifiedOwnerPartialExemption && z.claim.year ≥ 2013 && z.claim.year < 2017))],
   [val old 100000],
   [cancel old],
   [ok (old && v.historical.any (·.canceledOrBarredTax > 0))]]

def affordableSite214_19Rows (x : AffordableDevelopmentFacts) : TradeRows :=
  let v := exemptDevelopment x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let next := v.historical.any (·.taxedYears == 2017)
  let cancel (valid : Bool) := cashProjection (v.historical.filter fun _ => valid) (fun z => z.canceledOrBarredTax+z.relatedCharges)

  [[ok next],
   [traceIf next "Prior statutory ceiling"],
   [ok (x.excess.any (fun z => z.eligibleRentalSolelyByOccupancy))],
   [ok (x.excess.any (fun z => z.prohibitedPartnership))],
   [ok (x.excess.any (fun z => z.qualifiedOwnerPartialExemption))],
   [ok (x.excess.any (fun z => z.qualifiedOwnerPartialExemption && z.claim.year ≥ 2017 && z.claim.year < 2019))],
   [val next 20000000],
   [cancel next],
   [ok (next && v.historical.any (·.canceledOrBarredTax > 0))]]

def affordableSite214_18Rows (x : AffordableDevelopmentFacts) : TradeRows :=
  let v := exemptDevelopment x
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)
  let kind (k : TrustDwelling) := ok (x.trust.any (·.kind == k))
  let report := v.eligibleTrustLien && x.decision.stamp ≥ 20260930 && x.decision.year < 2032
  let early := x.purchased.year < 2022

  List.flatten
    [[[cashProjection v.trustExemptValue (fun z => z)],
      [ok (x.trust.any (fun z => z.developmentIntended))],
      [kind .singleFamily],
      [kind .multifamilyOwner],
      [kind .cooperative],
      [kind .rental],
      [ok v.residentsQualified],
      [ok v.restrictionTimely],
      [ok x.trust.isSome],
      [ok (x.trust.any (fun z => z.kind != .rental && z.restrictionsMeetApplicableStandard))],
      [ok (x.trust.any (fun z => z.kind == .rental && z.restrictionsMeetApplicableStandard))],
      [ok (x.trust.any (fun z => z.filedCopy))],
      [ok (v.eligibleTrustLien && x.vacantHeld)],
      [ok v.rentalTo214],
      [ok x.trust.isSome],
      [ok (x.trust.any (fun z => z.communityTrust402))],
      [day x.started],
      [kind .cooperative],
      [ok (x.trust.any (fun z => z.lowerIncomeForRental))],
      [ok (x.trust.any (fun z => z.lowOrModerateForOwners))],
      [ok v.residentsQualified],
      [ok (x.trust.any (fun z => z.kind != .rental && z.lowOrModerateForOwners))],
      [ok (x.trust.any (fun z => z.kind == .rental && z.lowerIncomeForRental))],
      [ok (x.trust.any (fun z => z.allNonManagerRentalAffordable))],
      [cashProjection v.trustDefaultTax (fun z => z)],
      [day (v.trustDeadline.filter fun _ => early)],
      [day (v.trustDeadline.filter fun _ => !early)],
      [traceIf v.trustDefaultTax.isSome "Notify assessor of construction default"],
      [ok v.eligibleTrustLien],
      [ok (v.eligibleTrustLien && early)],
      [ok (v.eligibleTrustLien && !early)],
      [ok (v.eligibleTrustLien && x.lienYear ≥ 2032)]],
     List.replicate 4 [traceIf report "Measure restricted affordable housing development, rehabilitation and ownership"],
     [[ok report],
      [cashProjection (v.trustExemptValue.filter fun _ => report) Int.ofNat],
      [num ((x.trust.filter fun _ => report).map (·.unitsCreated))],
      [traceIf report "BOE annually collects assessment and unit counts"],
      [dateIf report ⟨2031,1,1⟩],
      [ok (x.trust.any (fun z => report && z.reportedIndicators))],
      [traceIf report "County assessor supplies available indicators to BOE"],
      [ok (x.decision.stamp ≥ 20260930 && x.decision.year < 2032)]]]

def developmentReliefCalcRule (k : String) (x : AffordableDevelopmentFacts) : Option (Resolution DevelopmentDecision) := do
  guard (["CA:214.06@RTC214.06.20146712","CA:214.06@RTC214.06.20146933","CA:214.07@RTC214.07.20146713","CA:214.08@RTC214.08.20146934","CA:214.09@RTC214.09.20146714","CA:214.15@RTC214.15.19999272","CA:214.15.1@RTC214.15.1.2023131203","CA:214.16@RTC214.16.20085243","CA:214.17@RTC214.17.20168362","CA:214.19@RTC214.19.20186942","CA:214.18@RTC214.18.20268681"].contains k)
  let r ← applyExemptDevelopment x
  return .onlyWhen true r r

theorem developmentReliefCalc_exact (k : String) (x : AffordableDevelopmentFacts) (r : DevelopmentDecision) :
    resolve (developmentReliefCalcRule k) x = some r ↔ permits (developmentReliefCalcRule k) x r :=
  prescribed_effect _ _ _

inductive DevelopmentReliefQuestion where
  | affordableSite214_06A (facts : AffordableDevelopmentFacts)
  | affordableSite214_06B (facts : AffordableDevelopmentFacts)
  | affordableSite214_07 (facts : AffordableDevelopmentFacts)
  | affordableSite214_08 (facts : AffordableDevelopmentFacts)
  | affordableSite214_09 (facts : AffordableDevelopmentFacts)
  | affordableSite214_15 (facts : AffordableDevelopmentFacts)
  | affordableSite214_15_1 (facts : AffordableDevelopmentFacts)
  | affordableSite214_16 (facts : AffordableDevelopmentFacts)
  | affordableSite214_17 (facts : AffordableDevelopmentFacts)
  | affordableSite214_19 (facts : AffordableDevelopmentFacts)
  | affordableSite214_18 (facts : AffordableDevelopmentFacts)
  deriving Repr, ToJson, FromJson

def developmentReliefPlan : DevelopmentReliefQuestion → Plan TradeEffect
  | .affordableSite214_06A x => ⟨"CA:214.06@RTC214.06.20146712",affordableSite214_06ARows x⟩
  | .affordableSite214_06B x => ⟨"CA:214.06@RTC214.06.20146933",affordableSite214_06BRows x⟩
  | .affordableSite214_07 x => ⟨"CA:214.07@RTC214.07.20146713",affordableSite214_07Rows x⟩
  | .affordableSite214_08 x => ⟨"CA:214.08@RTC214.08.20146934",affordableSite214_08Rows x⟩
  | .affordableSite214_09 x => ⟨"CA:214.09@RTC214.09.20146714",affordableSite214_09Rows x⟩
  | .affordableSite214_15 x => ⟨"CA:214.15@RTC214.15.19999272",affordableSite214_15Rows x⟩
  | .affordableSite214_15_1 x => ⟨"CA:214.15.1@RTC214.15.1.2023131203",affordableSite214_15_1Rows x⟩
  | .affordableSite214_16 x => ⟨"CA:214.16@RTC214.16.20085243",affordableSite214_16Rows x⟩
  | .affordableSite214_17 x => ⟨"CA:214.17@RTC214.17.20168362",affordableSite214_17Rows x⟩
  | .affordableSite214_19 x => ⟨"CA:214.19@RTC214.19.20186942",affordableSite214_19Rows x⟩
  | .affordableSite214_18 x => ⟨"CA:214.18@RTC214.18.20268681",affordableSite214_18Rows x⟩

abbrev developmentReliefRule := readPlan developmentReliefPlan
theorem developmentRelief_cases (k : String) (x : DevelopmentReliefQuestion) (v : Judgments TradeEffect) :
    resolve (developmentReliefRule k) x = some v ↔ permits (developmentReliefRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
