import TaxLaw.MarketEntries
import TaxLaw.PersonalRegistration
import TaxLaw.LicenseExempt
import TaxLaw.TribalPurposeAndCatch
import TaxLaw.ElectionContinuityForS
import TaxLaw.MotorAllocations

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
namespace RoadExemptionFacts
deriving instance Repr, ToJson, FromJson for LicenseFees.Modification, LicenseFees.ServiceCoach
end RoadExemptionFacts

structure AnnualVehicle where
  registrationDue : California.Date := ⟨2025,1,1⟩
  firstSoldNew : Option California.Date := none
  postmark : Option California.Date := none
  priceIncludingImprovements : Nat := 0
  excludedTaxesCents : Nat := 0
  disabilityCostsCents : Nat := 0
  priorClassCost : Nat := 0
  yearIndex : Nat := 0
  proratedMonths : Nat := 0
  commercialPounds : Nat := 0
  leasedByGovernmentDays : Nat := 0
  delinquencyDays : Nat := 0
  specializedExemptVehiclesOther : Nat := 0
  subjectToRegistrationType : Bool := true
  commercial9400 : Bool := false
  trailer5014 : Bool := false
  coachPermit : Bool := false
  equipmentCostSeparate : Bool := false
  disabledOwnerEarlierRequests : Bool := false
  use1976SecondRegistration : Bool := false
  coachCoOwnershipVerified : Bool := false
  used : Bool := false
  listedFamilyTransfer : Bool := false
  sellerDealer : Bool := false
  lessorEndToLessee : Bool := false
  alreadyPaidThisYear : Bool := false
  exception9563 : Bool := false
  departmentErrorCorrected : Bool := false
  schoolRulesExclusive : Bool := false
  privateNonprofitSchool : Bool := false
  contractPublicOrNonprofit : Bool := false
  contractStillRepaysWeightAndRegistration : Bool := false
  foundationMobile18551 : Bool := false
  newMobileOccupancy18613 : Bool := false
  collectionVerifiedCurrent : Bool := false
  notEnrolledBeforeOctober1984 : Bool := false
  backFeesAndPenaltiesPaid : Bool := false
  lastSaleUseTaxSatisfied : Bool := false
  specializedFederalFinancing : Bool := false
  soleSpecializedDesignatedNonprofit : Bool := false
  exemptRegistration : Bool := false
  certificateOfNonoperation : Bool := false
  vc5004 : Bool := false
  irp : Bool := false
  roadExpense : Bool := false
  transitExpense : Bool := false
  directorNotification : Bool := false
  veteran : Option LicenseFees.Veteran := none
  serviceCoach : Option LicenseFees.ServiceCoach := none
  modification : Option LicenseFees.Modification := none
  ordinaryReturn : Option LicenseFees.Registration := none
  deriving Repr, FromJson, ToJson

structure VehicleLicenseAssessment where
  veteranExempt : Option Bool
  school : Bool
  special : Bool
  propertyTax : Bool
  reinstated : Bool
  covered : Bool
  partialExclusion : Nat
  reclassified : Bool
  changes : Option (Bool × Bool)
  cost : Nat
  middle : Nat
  percent : Nat
  marketCents : Nat
  rateBP : Option Nat
  temporaryRate : Bool
  license : Option Nat
  annualLicense : Option Nat
  supplemental : Bool
  transportation : Option Nat
  singleAnnual : Bool
  addedSALTAndTaxUSCA : Option (Nat × Int × Int)
  deriving Repr, DecidableEq, ToJson

def assessVehicle (x : AnnualVehicle) : VehicleLicenseAssessment :=
  let due := x.registrationDue
  let months := x.proratedMonths
  let veteran := x.veteran.bind fun rider => do
    guard (rider.day == due)
    let z ← (LicenseFees.classify rider).toOption
    z.eligible
  let school := x.schoolRulesExclusive && (x.privateNonprofitSchool || x.contractPublicOrNonprofit) &&
    !x.contractStillRepaysWeightAndRegistration
  let special := x.specializedFederalFinancing ||
    (x.soleSpecializedDesignatedNonprofit && x.specializedExemptVehiclesOther < 600)
  let moved := x.foundationMobile18551 ||
    (x.newMobileOccupancy18613 && x.firstSoldNew.any (fun t => t.valid && t.stamp ≥ 19800701))
  let reinstated := x.firstSoldNew.any fun d => x.postmark.any fun t =>
    d.stamp ≤ t.stamp && LicenseFees.mobileHistoric d t x.delinquencyDays x.collectionVerifiedCurrent
      x.notEnrolledBeforeOctober1984 x.backFeesAndPenaltiesPaid x.lastSaleUseTaxSatisfied
  let exempt := school || special || x.leasedByGovernmentDays ≥ 30 || moved || veteran.getD false
  let covered := x.subjectToRegistrationType && !x.trailer5014 && !exempt
  let deduction := (x.serviceCoach.map LicenseFees.serviceExclusion).getD 0
  let reclassify := LicenseFees.changesMarket x.used x.listedFamilyTransfer x.sellerDealer x.lessorEndToLessee
  let net := if reclassify then x.priceIncludingImprovements-x.excludedTaxesCents-x.disabilityCostsCents
    else x.priorClassCost
  let midpoint := LicenseFees.midpointDollars net
  let percent := LicenseFees.valuePercent x.coachPermit x.yearIndex
  let market := midpoint*percent
  let taxable := market - deduction*100
  let rate := LicenseFees.primaryBP x.commercial9400 due
  let extra := LicenseFees.historicalExtra x.commercial9400 due
  let valid := due.valid && x.yearIndex > 0 && months ≤ 12 && (!x.coachPermit || !x.commercial9400) &&
    (!reclassify || x.priceIncludingImprovements ≥ x.excludedTaxesCents+x.disabilityCostsCents) &&
    (exempt || x.veteran.isNone || veteran.isSome)
  let annual := if !valid then none else if !covered || taxable == 0 then some 0 else rate.map fun n =>
      LicenseFees.feeRound (taxable * (n+(if extra then 15 else 0))) 1000000
  let fee := annual.map fun n => if n == 0 || months == 0 then n else LicenseFees.feeProrated n months
  let tifUse := due.year ≥ 2018 && LicenseFees.coveredForImprovement covered
      (x.commercialPounds > 10000) x.exemptRegistration x.certificateOfNonoperation x.vc5004 x.irp
  let tif := if !valid then none else if tifUse then LicenseFees.improvement due.year market else some 0
  let personal := x.ordinaryReturn.bind fun owner => do
    guard (due.year == 2025 && owner.classifiedCostCents == net && owner.registrationYearIndex == x.yearIndex)
    let t ← (LicenseFees.registration owner).toOption
    guard (fee == some t.feeDollars && tif == some t.improvementDollars && !x.coachPermit && !x.commercial9400)
    return (t.addedSALT,portfolioTaxes t.income)
  { veteranExempt := veteran
    school := school
    special := special
    propertyTax := moved
    reinstated := reinstated
    covered := covered
    partialExclusion := deduction
    reclassified := reclassify
    changes := x.modification.map (LicenseFees.modifications)
    cost := net
    middle := midpoint
    percent := percent
    marketCents := market
    rateBP := rate
    temporaryRate := extra
    license := fee
    annualLicense := annual
    supplemental := tifUse
    transportation := tif
    singleAnnual := x.used && x.alreadyPaidThisYear && !x.exception9563
    addedSALTAndTaxUSCA := personal }

def applyAssessVehicle (x : AnnualVehicle) := some (assessVehicle x)
def licensedVehicleExample : AnnualVehicle :=
  {priceIncludingImprovements := 6000000,yearIndex := 1, ordinaryReturn := some (LicenseFees.car false)}

def purpleLicense (later survivor : Bool) : AnnualVehicle :=
  let v := LicenseFees.purple later survivor
  {licensedVehicleExample with registrationDue := v.day, veteran := some v, ordinaryReturn := none}

theorem service_and_vehicle_boundary :
   (assessVehicle (purpleLicense false true)).license = some 391 ∧
   (assessVehicle (purpleLicense true true)).license = some 0 ∧
   LicenseFees.improvement 2025 5999999 = some 194 ∧
   (assessVehicle licensedVehicleExample).transportation = some 227 := by decide +kernel

def vehicleDue10752Rows (x : AnnualVehicle) : TradeRows :=
  let v := assessVehicle x
  let val (b : Bool) (n : Nat) := valueIf b n
  let active := v.covered && x.registrationDue.valid
  let coach := x.coachPermit
  let ordinary (c : Bool) := active && !x.commercial9400 && coach == c
  let rate (c : Bool) (phase : Nat) := ratioIf (ordinary c && (if x.registrationDue.stamp < 20090519 then 0 else if v.temporaryRate then 1 else 2) == phase && v.rateBP.isSome) (v.rateBP.getD 0) 10000

  [[val (ordinary false && v.license.isSome) (v.license.getD 0)],
   [rate false 0],
   [rate false 1],
   [rate false 2],
   [ratioIf (active && x.commercial9400) 65 10000],
   [ratioIf (ordinary false && v.temporaryRate) 35 10000]]

def vehicleDue10753Rows (x : AnnualVehicle) : TradeRows :=
  let v := assessVehicle x
  let ok (b : Bool) := traceIf b "Applicable"
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let active := v.covered && x.registrationDue.valid

  [[pay active v.cost],
   [ok (!v.reclassified)],
   [ok (v.changes.any (fun z => z.1 || z.2))],
   [ok (v.changes.any (fun z => !z.1))],
   [ok (x.modification.any (fun z => z.costExRepairsAndLikeEngine < 2000))],
   [ok (x.modification.any (fun z => z.exemptEmissionsOrDisability))],
   [pay true x.disabilityCostsCents],
   [ok (x.modification.any (fun z => z.regulatedCommercial))],
   [ok (x.modification.any (fun z => z.exemptEmissionsOrDisability))],
   [ok (x.modification.any (fun z => z.temporaryCamperOrCarphoneNotOwned))],
   [ok (x.modification.any (fun z => z.temporaryCamperOrCarphoneNotOwned))],
   [ok x.trailer5014]]

def vehicleDue10757Rows (x : AnnualVehicle) : TradeRows :=
  let v := assessVehicle x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok v.singleAnnual],
   [ok x.departmentErrorCorrected]]

def vehicleDue10758Rows (x : AnnualVehicle) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok x.subjectToRegistrationType],
   [ok (x.subjectToRegistrationType || x.vc5004)]]

def vehicleDue10759Rows (x : AnnualVehicle) : TradeRows :=
  let v := assessVehicle x
  let ok (b : Bool) := traceIf b "Applicable"

  [[cashProjection v.license (fun z => z)],
   [ok (v.license.any (fun z => z == 1))]]

def vehicleDue10760Rows (x : AnnualVehicle) : TradeRows :=
  let v := assessVehicle x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok v.reinstated],
   [traceIf x.postmark.isSome "Housing Department and county offices provide applications"],
   [ok x.collectionVerifiedCurrent],
   [ok (x.notEnrolledBeforeOctober1984 && x.backFeesAndPenaltiesPaid)],
   [ok x.lastSaleUseTaxSatisfied],
   [traceIf v.reinstated "Reinstate VLF and notify assessor to remove from property roll"]]

def vehicleDue10782Rows (x : AnnualVehicle) : TradeRows :=
  let v := assessVehicle x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok (x.leasedByGovernmentDays ≥ 30)],
   [ok v.school],
   [ok (v.school && x.privateNonprofitSchool)],
   [ok (v.school && x.contractPublicOrNonprofit)],
   [ok x.contractStillRepaysWeightAndRegistration]]

def vehicleDue10784Rows (x : AnnualVehicle) : TradeRows :=
  let v := assessVehicle x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok x.foundationMobile18551],
   [ok (x.foundationMobile18551 && v.propertyTax)]]

def vehicleDue10785Rows (x : AnnualVehicle) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok (x.newMobileOccupancy18613 && x.firstSoldNew.any (fun d => d.valid && d.stamp ≥ 19800701))],
   [ok (x.newMobileOccupancy18613 && x.firstSoldNew.any (fun d => d.valid && d.stamp ≥ 19800701))]]

def vehicleDue10788Rows (x : AnnualVehicle) : TradeRows :=
  let v := assessVehicle x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n

  List.flatten
    [[[val x.serviceCoach.isSome v.partialExclusion],
      [val (x.serviceCoach.any (fun p => !p.withinIncomeLimit)) v.partialExclusion],
      [val (x.serviceCoach.any (·.withinIncomeLimit)) v.partialExclusion],
      [ok (x.serviceCoach.any (fun z => z.veteranOrUnmarriedSurvivor))],
      [ok (x.serviceCoach.any (fun z => z.residentOnEntry || (z.residentNov71972 && z.blindOrLostTwoLimbs) || (z.residentJan11975 && z.totallyDisabled)))],
      [cashProjection x.serviceCoach (fun z => z.marketInterest)]],
     List.replicate 4 [ok x.coachCoOwnershipVerified],
     [[ok (x.serviceCoach.any (fun z => z.blindOrLostTwoLimbs))]]]

def vehicleDue10789Rows (x : AnnualVehicle) : TradeRows :=
  let v := assessVehicle x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok v.special],
   [ok x.specializedFederalFinancing],
   [ok (x.soleSpecializedDesignatedNonprofit && x.specializedExemptVehiclesOther < 600)]]

def vehicleDue11050Rows (x : AnnualVehicle) : TradeRows :=
  let v := assessVehicle x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok v.supplemental],
   [ok (x.roadExpense || x.transitExpense)],
   [ok x.roadExpense],
   [ok x.transitExpense],
   [cashProjection v.transportation (fun z => z)],
   [ok v.supplemental],
   [ok (x.commercialPounds > 10000)],
   [ok x.exemptRegistration],
   [ok x.certificateOfNonoperation],
   [ok x.vc5004],
   [ok x.irp]]

def vehicleDue11051Rows (x : AnnualVehicle) : TradeRows :=
  let v := assessVehicle x
  let ok (b : Bool) := traceIf b "Applicable"

  [[cashProjection v.transportation (fun z => z)],
   [dateIf v.supplemental x.registrationDue],
   [ok v.supplemental],
   [ok (x.roadExpense || x.transitExpense)]]

def vehicleDue11052Rows (x : AnnualVehicle) : TradeRows :=
  let v := assessVehicle x
  let val (b : Bool) (n : Nat) := valueIf b n
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let year := x.registrationDue.year
  let bracket (tier : Nat) := cashProjection (v.transportation.filter fun _ => v.supplemental && LicenseFees.tier v.marketCents == tier) (fun n => Int.ofNat n)

  [[pay v.supplemental v.marketCents],
   [bracket 0],
   [bracket 1],
   [bracket 2],
   [bracket 3],
   [bracket 4],
   [val (year ≥ 2020 && v.supplemental && v.transportation.isSome) (v.transportation.getD 0)],
   [checkIf (v.supplemental && v.transportation.isNone) "Check base and CPI-adjusted DMV fee"]]

def vehicleDue10783ARows (x : AnnualVehicle) : TradeRows :=
  let v := assessVehicle x
  let ok (b : Bool) := traceIf b "Applicable"
  let applies (later spouse : Bool) := x.veteran.any (LicenseFees.version later spouse)
  let relief (later spouse : Bool) (k : LicenseFees.Service) := ok (applies later spouse && x.veteran.any (fun p => p.reason == k && (if spouse then p.electedToRetainRelevantPlates else p.proofIfDemanded)))

  [[ok (applies false false && v.veteranExempt.getD false)],
   [ok (applies false false && x.veteran.any (·.ownsOneDesignated9105Vehicle))],
   [relief false false .disabledUnder295_7],
   [ok (applies false false && x.veteran.any (·.proofIfDemanded))],
   [relief false false .formerAmericanPrisoner],
   [relief false false .veteranMedal],
   [dateIf true ⟨2027,1,1⟩]]

def vehicleDue10783BRows (x : AnnualVehicle) : TradeRows :=
  let v := assessVehicle x
  let ok (b : Bool) := traceIf b "Applicable"
  let applies (later spouse : Bool) := x.veteran.any (LicenseFees.version later spouse)
  let relief (later spouse : Bool) (k : LicenseFees.Service) := ok (applies later spouse && x.veteran.any (fun p => p.reason == k && (if spouse then p.electedToRetainRelevantPlates else p.proofIfDemanded)))

  [[ok (applies true false && v.veteranExempt.getD false)],
   [ok (applies true false && x.veteran.any (·.ownsOneDesignated9105Vehicle))],
   [relief true false .disabledUnder295_7],
   [ok (applies true false && x.veteran.any (·.proofIfDemanded))],
   [relief true false .formerAmericanPrisoner],
   [relief true false .veteranMedal],
   [relief true false .purpleHeart],
   [dateIf true ⟨2027,1,1⟩]]

def vehicleDue10783_2ARows (x : AnnualVehicle) : TradeRows :=
  let v := assessVehicle x
  let ok (b : Bool) := traceIf b "Applicable"
  let applies (later spouse : Bool) := x.veteran.any (LicenseFees.version later spouse)
  let relief (later spouse : Bool) (k : LicenseFees.Service) := ok (applies later spouse && x.veteran.any (fun p => p.reason == k && (if spouse then p.electedToRetainRelevantPlates else p.proofIfDemanded)))

  [[ok (applies false true && v.veteranExempt.getD false)],
   [relief false true .formerAmericanPrisoner],
   [relief false true .veteranMedal],
   [ok (applies false true && x.veteran.any (·.ownsOneDesignated9105Vehicle))],
   [dateIf true ⟨2027,1,1⟩]]

def vehicleDue10783_2BRows (x : AnnualVehicle) : TradeRows :=
  let v := assessVehicle x
  let ok (b : Bool) := traceIf b "Applicable"
  let applies (later spouse : Bool) := x.veteran.any (LicenseFees.version later spouse)
  let relief (later spouse : Bool) (k : LicenseFees.Service) := ok (applies later spouse && x.veteran.any (fun p => p.reason == k && (if spouse then p.electedToRetainRelevantPlates else p.proofIfDemanded)))

  [[ok (applies true true && v.veteranExempt.getD false)],
   [relief true true .formerAmericanPrisoner],
   [relief true true .veteranMedal],
   [relief true true .purpleHeart],
   [ok (applies true true && x.veteran.any (·.ownsOneDesignated9105Vehicle))],
   [dateIf true ⟨2027,1,1⟩]]

def vehicleDue10752_1Rows (x : AnnualVehicle) : TradeRows :=
  let v := assessVehicle x
  let val (b : Bool) (n : Nat) := valueIf b n
  let active := v.covered && x.registrationDue.valid
  let coach := x.coachPermit
  let ordinary (c : Bool) := active && !x.commercial9400 && coach == c
  let rate (c : Bool) (phase : Nat) := ratioIf (ordinary c && (if x.registrationDue.stamp < 20090519 then 0 else if v.temporaryRate then 1 else 2) == phase && v.rateBP.isSome) (v.rateBP.getD 0) 10000

  [[val (ordinary true && v.license.isSome) (v.license.getD 0)],
   [rate true 0],
   [rate true 1],
   [rate true 2],
   [ratioIf (ordinary true && v.temporaryRate) 35 10000]]

def vehicleDue10752_2Rows (x : AnnualVehicle) : TradeRows :=
  let v := assessVehicle x
  let active := v.covered && x.registrationDue.valid

  [[ratioIf (active && v.temporaryRate) 15 10000],
   [traceIf v.temporaryRate "Transfer net amount to Local Safety and Protection Account"]]

def vehicleDue10752_5Rows (x : AnnualVehicle) : TradeRows :=
  let v := assessVehicle x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok v.temporaryRate],
   [dateIf true ⟨if x.directorNotification then 2013 else 2011,7,1⟩]]

def vehicleDue10753_2Rows (x : AnnualVehicle) : TradeRows :=
  let v := assessVehicle x
  let val (b : Bool) (n : Nat) := valueIf b n
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let active := v.covered && x.registrationDue.valid

  [[pay active v.cost],
   [val active v.middle],
   [pay active v.marketCents,ratioIf active v.percent 100],
   [checkIf active "Verify effective date of class schedule"]]

def vehicleDue10753_3Rows (x : AnnualVehicle) : TradeRows :=
  let v := assessVehicle x
  let ok (b : Bool) := traceIf b "Applicable"
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let coach := x.coachPermit
  let year := x.registrationDue.year

  [[pay coach v.marketCents,ratioIf coach v.percent 100],
   [ok (year == 1976 && x.use1976SecondRegistration)]]

def vehicleDue10753_4Rows (x : AnnualVehicle) : TradeRows :=
  let v := assessVehicle x
  let ok (b : Bool) := traceIf b "Applicable"
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let coach := x.coachPermit

  [[ok (coach && x.equipmentCostSeparate)],
   [pay coach v.cost]]

def vehicleDue10753_6Rows (x : AnnualVehicle) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let pay (b : Bool) (n : Nat) := ratioIf b n 100

  [[pay true x.disabilityCostsCents],
   [pay x.disabledOwnerEarlierRequests x.disabilityCostsCents],
   [traceIf x.disabledOwnerEarlierRequests "Prospective effect only"],
   [ok x.disabledOwnerEarlierRequests]]

def vehicleDue10753_7Rows (x : AnnualVehicle) : TradeRows :=
  let v := assessVehicle x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok (x.used && x.alreadyPaidThisYear)],
   [ok (x.used && x.alreadyPaidThisYear && v.reclassified)]]

def annualVehicleLicensesCalcRule (k : String) (x : AnnualVehicle) : Option (Resolution VehicleLicenseAssessment) := do
  guard (["CA:10752@RTC10752.2011352","CA:10753@RTC10753.20035949","CA:10757@RTC10757.19711353","CA:10758@RTC10758.198312867","CA:10759@RTC10759.19983223","CA:10760@RTC10760.19853971","CA:10782@RTC10782.19741204","CA:10784@RTC10784.19802859","CA:10785@RTC10785.198028510","CA:10788@RTC10788.19803711","CA:10789@RTC10789.19976671","CA:11050@RTC11050.20172011","CA:11051@RTC11051.20172012","CA:11052@RTC11052.2017531","CA:10783@RTC10783.20223823","CA:10783@RTC10783.20223824","CA:10783.2@RTC10783.2.20223825","CA:10783.2@RTC10783.2.2023131206","CA:10752.1@RTC10752.1.2011354","CA:10752.2@RTC10752.2.2012728168","CA:10752.5@RTC10752.5.20096051","CA:10753.2@RTC10753.2.200421132","CA:10753.3@RTC10753.3.19741051","CA:10753.4@RTC10753.4.19761043","CA:10753.6@RTC10753.6.1977373","CA:10753.7@RTC10753.7.200359410"].contains k)
  let r ← applyAssessVehicle x
  return .onlyWhen true r r

theorem annualVehicleLicensesCalc_exact (k : String) (x : AnnualVehicle) (r : VehicleLicenseAssessment) :
    resolve (annualVehicleLicensesCalcRule k) x = some r ↔ permits (annualVehicleLicensesCalcRule k) x r :=
  prescribed_effect _ _ _

inductive AnnualVehicleLicensesQuestion where
  | vehicleDue10752 (facts : AnnualVehicle)
  | vehicleDue10753 (facts : AnnualVehicle)
  | vehicleDue10757 (facts : AnnualVehicle)
  | vehicleDue10758 (facts : AnnualVehicle)
  | vehicleDue10759 (facts : AnnualVehicle)
  | vehicleDue10760 (facts : AnnualVehicle)
  | vehicleDue10782 (facts : AnnualVehicle)
  | vehicleDue10784 (facts : AnnualVehicle)
  | vehicleDue10785 (facts : AnnualVehicle)
  | vehicleDue10788 (facts : AnnualVehicle)
  | vehicleDue10789 (facts : AnnualVehicle)
  | vehicleDue11050 (facts : AnnualVehicle)
  | vehicleDue11051 (facts : AnnualVehicle)
  | vehicleDue11052 (facts : AnnualVehicle)
  | vehicleDue10783A (facts : AnnualVehicle)
  | vehicleDue10783B (facts : AnnualVehicle)
  | vehicleDue10783_2A (facts : AnnualVehicle)
  | vehicleDue10783_2B (facts : AnnualVehicle)
  | vehicleDue10752_1 (facts : AnnualVehicle)
  | vehicleDue10752_2 (facts : AnnualVehicle)
  | vehicleDue10752_5 (facts : AnnualVehicle)
  | vehicleDue10753_2 (facts : AnnualVehicle)
  | vehicleDue10753_3 (facts : AnnualVehicle)
  | vehicleDue10753_4 (facts : AnnualVehicle)
  | vehicleDue10753_6 (facts : AnnualVehicle)
  | vehicleDue10753_7 (facts : AnnualVehicle)
  deriving Repr, ToJson, FromJson

def annualVehicleLicensesPlan : AnnualVehicleLicensesQuestion → Plan TradeEffect
  | .vehicleDue10752 x => ⟨"CA:10752@RTC10752.2011352",vehicleDue10752Rows x⟩
  | .vehicleDue10753 x => ⟨"CA:10753@RTC10753.20035949",vehicleDue10753Rows x⟩
  | .vehicleDue10757 x => ⟨"CA:10757@RTC10757.19711353",vehicleDue10757Rows x⟩
  | .vehicleDue10758 x => ⟨"CA:10758@RTC10758.198312867",vehicleDue10758Rows x⟩
  | .vehicleDue10759 x => ⟨"CA:10759@RTC10759.19983223",vehicleDue10759Rows x⟩
  | .vehicleDue10760 x => ⟨"CA:10760@RTC10760.19853971",vehicleDue10760Rows x⟩
  | .vehicleDue10782 x => ⟨"CA:10782@RTC10782.19741204",vehicleDue10782Rows x⟩
  | .vehicleDue10784 x => ⟨"CA:10784@RTC10784.19802859",vehicleDue10784Rows x⟩
  | .vehicleDue10785 x => ⟨"CA:10785@RTC10785.198028510",vehicleDue10785Rows x⟩
  | .vehicleDue10788 x => ⟨"CA:10788@RTC10788.19803711",vehicleDue10788Rows x⟩
  | .vehicleDue10789 x => ⟨"CA:10789@RTC10789.19976671",vehicleDue10789Rows x⟩
  | .vehicleDue11050 x => ⟨"CA:11050@RTC11050.20172011",vehicleDue11050Rows x⟩
  | .vehicleDue11051 x => ⟨"CA:11051@RTC11051.20172012",vehicleDue11051Rows x⟩
  | .vehicleDue11052 x => ⟨"CA:11052@RTC11052.2017531",vehicleDue11052Rows x⟩
  | .vehicleDue10783A x => ⟨"CA:10783@RTC10783.20223823",vehicleDue10783ARows x⟩
  | .vehicleDue10783B x => ⟨"CA:10783@RTC10783.20223824",vehicleDue10783BRows x⟩
  | .vehicleDue10783_2A x => ⟨"CA:10783.2@RTC10783.2.20223825",vehicleDue10783_2ARows x⟩
  | .vehicleDue10783_2B x => ⟨"CA:10783.2@RTC10783.2.2023131206",vehicleDue10783_2BRows x⟩
  | .vehicleDue10752_1 x => ⟨"CA:10752.1@RTC10752.1.2011354",vehicleDue10752_1Rows x⟩
  | .vehicleDue10752_2 x => ⟨"CA:10752.2@RTC10752.2.2012728168",vehicleDue10752_2Rows x⟩
  | .vehicleDue10752_5 x => ⟨"CA:10752.5@RTC10752.5.20096051",vehicleDue10752_5Rows x⟩
  | .vehicleDue10753_2 x => ⟨"CA:10753.2@RTC10753.2.200421132",vehicleDue10753_2Rows x⟩
  | .vehicleDue10753_3 x => ⟨"CA:10753.3@RTC10753.3.19741051",vehicleDue10753_3Rows x⟩
  | .vehicleDue10753_4 x => ⟨"CA:10753.4@RTC10753.4.19761043",vehicleDue10753_4Rows x⟩
  | .vehicleDue10753_6 x => ⟨"CA:10753.6@RTC10753.6.1977373",vehicleDue10753_6Rows x⟩
  | .vehicleDue10753_7 x => ⟨"CA:10753.7@RTC10753.7.200359410",vehicleDue10753_7Rows x⟩

abbrev annualVehicleLicensesRule := readPlan annualVehicleLicensesPlan
theorem annualVehicleLicenses_cases (k : String) (x : AnnualVehicleLicensesQuestion) (v : Judgments TradeEffect) :
    resolve (annualVehicleLicensesRule k) x = some v ↔ permits (annualVehicleLicensesRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
