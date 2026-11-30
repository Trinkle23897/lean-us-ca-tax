import TaxLaw.HorseTax
import TaxLaw.CorrectingCountyRolls

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
structure ReportableAirframe where
  flownAtLeastOnce : Bool
  designedOrUsedForFlight : Bool
  safetyDevice : Bool
  rocketOrMissile : Bool
  exclusivelyCarrier : Bool
  airTransportation : Bool
  authorizedFAA : Bool
  airTaxi1154 : Bool
  requested5365 : Bool
  due : Date
  filed : Option Date
  marketUnreported : Nat
  timelyWrittenAbatementRequest : Bool
  boardFoundReasonableCause : Bool
  willfulNeglect : Bool
  abated : Bool
  deriving Repr, ToJson, FromJson
def airframeRows (src : String) (p : ReportableAirframe) : Plan RegionalEffect :=
  let carrier := p.exclusivelyCarrier && p.airTransportation && p.authorizedFAA
  let excluded := p.rocketOrMissile || carrier || p.airTaxi1154
  let applies := p.flownAtLeastOnce && p.designedOrUsedForFlight && !p.safetyDevice && !excluded
  let late := applies && p.requested5365 && p.due.valid && p.filed.all Date.valid && !paidByDate p.due p.filed
  let may := late && p.timelyWrittenAbatementRequest && p.boardFoundReasonableCause && !p.willfulNeglect
  let abated := may && p.abated
  if src=="5303" then ⟨src,[regionalRow applies "Aircraft.",parcelTest excluded,parcelTest p.rocketOrMissile,parcelTest carrier,parcelTest p.airTaxi1154]⟩
  else ⟨src,[regionalRow late "Add to current roll aircraft value." ++ measured late ((p.marketUnreported : Rat)/10),
    regionalRow may "County equalization or appeals board may abate.",
    regionalRow abated "Cancel or refund as erroneous charge or collection." ++ measured abated ((p.marketUnreported : Rat)/10)]⟩
structure DomiciledHorse where
  calendarYear : Nat
  horse : SpecialAssets.Horse
  servesOnlyOwnersMares : Bool
  comparableFeesCents : List Nat
  boardRequires469 : Bool
  actuallyCollected : Nat
  interestAndPenalty : Nat
  city : Bool
  anySchool : Bool
  bothElementaryAndHigh : Bool
  deriving Repr, ToJson, FromJson
def horseAccountRows (src : String) (p : DomiciledHorse) : Plan RegionalEffect :=
  let h := p.horse.history
  let home := SpecialAssets.domicile h
  let county := match home with | .here place => place | .outOfState => "Out of state."
  let taxable := p.calendarYear≥1973 && SpecialAssets.system h == .inLieu
  let stallion := p.horse.differentMaresForRacing≥3 && p.servesOnlyOwnersMares
  let assessed := if stallion then {p.horse with priorStudFeesCents := p.comparableFeesCents} else p.horse
  let valid := (SpecialAssets.horseTax assessed).isOk && (!stallion || !p.comparableFeesCents.isEmpty)
  let amount := SpecialAssets.amountHorse assessed
  let pool := p.actuallyCollected+p.interestAndPenalty
  let twelfths := SpecialAssets.schools p.city pool
  let school := p.anySchool || p.bothElementaryAndHigh
  let emit := fun (ok : Bool) (n : Nat) => measured ok ((n : Rat)/12)
  let rows := match src with
  | "5720.6" => [regionalRow true county,regionalRow h.januaryQuarters.isSome "Use January 1 home ranch or off-track quarters.",
    regionalRow h.januaryQuarters.isNone "Use owner's January 1 residence."]
  | "5722" => [regionalRow taxable "Annual tax payable by owner." ++ seek (taxable && !valid) "Verify classification, prior breeding, race activity and fees.",
    regionalAmount (valid && taxable && amount.taxDollars.isSome) (100*amount.taxDollars.getD 0) ++
      regionalRow (taxable && stallion) "Use maximum comparable open-market stud fee under Rule 1047(b)."]
  | "5765" => [regionalRow taxable "County assessor may audit records for correct reporting and payment.",
    regionalRow (taxable && p.boardRequires469) "Conduct audits prescribed by board."]
  | _ =>
    let inside := taxable && school && p.city
    let outside := taxable && school && !p.city
    [regionalRow taxable "Auditor allocates promptly." ++ regionalAmount taxable pool,
     regionalRow inside "City, schools, county." ++ emit inside twelfths.city ++ emit inside (twelfths.elementary+twelfths.high) ++ emit inside twelfths.county,
     regionalRow outside "Schools, county." ++ emit outside (twelfths.elementary+twelfths.high) ++ emit outside twelfths.county,
     regionalRow (taxable && p.bothElementaryAndHigh) "Each of elementary and high. Exclude all other schools." ++
       emit (taxable && p.bothElementaryAndHigh) twelfths.high,
     regionalRow taxable "Auditor supplies fair allocation details." ++ seek (taxable && !school) "Resolve domicile and school districts."]
  ⟨src,rows⟩
def stallionDistricts : DomiciledHorse :=
  ⟨2025,SpecialAssets.competing 13 true,true,[300000,500000],true,33000,1980,true,true,true⟩
theorem both_school_districts (inside : Bool) (n : Nat) :
    let s := SpecialAssets.schools inside n
    s.city+s.county+s.elementary+s.high=12*n ∧ s.high=s.elementary := by
  cases inside <;> simp [SpecialAssets.schools] <;> omega

inductive SettlingAirline where
  | alaska | american | continental | delta | federalExpress | northwest | transWorld | united
  | ups | usAirways | wingsWest | southwest | americaWest | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure AirlineRelease where
  originalOrPredecessor : SettlingAirline
  settlementOrRequiredWaiver : Bool
  releases401_15Through2003And107_9 : Bool
  excludesExistingAmericaWestAdversary : Bool
  resolutionLimitedToDisputedYears : Bool
  deriving Repr, ToJson, FromJson
def releaseApplies (county : String) (r : AirlineRelease) :=
  let excluded := r.excludesExistingAmericaWestAdversary
  r.settlementOrRequiredWaiver && r.releases401_15Through2003And107_9 &&
    (!excluded || (r.originalOrPredecessor==.americaWest && r.resolutionLimitedToDisputedYears &&
      ["Orange","San Bernardino","Sacramento","San Mateo","Alameda","San Diego"].contains county))
structure AirlineTaxCredit where
  county : String
  annualYear : Nat
  claimant : AirlineRelease
  otherAssessedAirlines : List AirlineRelease
  initialScheduleFiled : Date
  revision : Option Date
  scheduledToThisAirline : Nat
  allocatedToOthers : Nat
  taxesDueToCounty : Nat
  certificatedEscape401_15 : Bool
  escapeLevied : Date
  escapeFiscalYear : Nat
  transactionTaxIncrease : Nat
  attributableInterestPenalties : Nat
  priorSeparateSettlementYear : Option Nat
  deriving Repr, ToJson, FromJson
def airCreditRows (src : String) (p : AirlineTaxCredit) : Plan RegionalEffect :=
  let listed := p.claimant.originalOrPredecessor != .other
  let mine := releaseApplies p.county p.claimant
  let allSigned := mine && p.otherAssessedAirlines.all (fun r => r.originalOrPredecessor==.other || releaseApplies p.county r)
  let county := ParcelRefund.airCredit p.annualYear allSigned p.county
  let yearCap := county.getD 0 * 100
  let date : Date := ⟨p.annualYear,6,30⟩
  let valid := p.initialScheduleFiled.valid && p.initialScheduleFiled.stamp<19980630 &&
    p.revision.all (withinProgram p.initialScheduleFiled date) && p.scheduledToThisAirline+p.allocatedToOthers≤yearCap
  let earned := listed && county.isSome && valid
  let escape := mine && p.certificatedEscape401_15 && p.escapeLevied.valid && p.escapeLevied.stamp≥19980401 && p.escapeFiscalYear≤1997
  ⟨src,[regionalRow (listed && allSigned) "County settlement credits for airport possessory interests and aircraft disputes.",
    regionalAmount (listed && county.isSome) (5*yearCap),dueOn county.isSome date ++ regionalAmount county.isSome yearCap ++
      regionalAmount earned (min p.scheduledToThisAirline p.taxesDueToCounty) ++
      seek (listed && county.isSome && !valid) "Obtain timely agreed allocation from designated representative within county cap.",
    regionalRow escape "Separate sale/leaseback or purchase-rights assignment credit." ++
      measured escape ((p.transactionTaxIncrease : Rat)/2 + p.attributableInterestPenalties),
    regionalRow p.certificatedEscape401_15 "Assessor gives auditor calculation data at enrollment.",
    parcelTest mine ++ parcelTest allSigned ++ regionalRow true "Aircraft allocation and written airport premises exceptions survive. Waiver conditioned on compliant valuations.",
    parcelTest (mine && p.claimant.excludesExistingAmericaWestAdversary) ++
      regionalRow p.priorSeparateSettlementYear.isSome "Honor prior separate settlements for expressly settled years." ++
      regionalRow (p.priorSeparateSettlementYear.any (·≤1997)) "Only those years through 1997–98 may support assessment challenge under earlier settlement."]⟩
def historicalCarrier : AirlineTaxCredit :=
  ⟨"Alameda",1998,⟨.americaWest,true,true,true,true⟩,[⟨.delta,true,true,false,false⟩],⟨1998,6,29⟩,none,
    200000,88902200,185000,true,⟨1998,5,1⟩,1997,95000,4200,some 1996⟩
end TaxLaw.StateProcedureLaw
