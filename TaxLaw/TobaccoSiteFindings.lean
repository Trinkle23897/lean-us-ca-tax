import TaxLaw.MarketEntries
import TaxLaw.TobaccoAssessment

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

inductive TobContinuity where
  | fresh | survivor | spouse | receiver | partner | move
  deriving Repr, DecidableEq, ToJson, FromJson
inductive TobExportAct where
  | absent | receiveSellOrReland | subsequent | aid
  deriving Repr, DecidableEq, ToJson, FromJson
structure TobaccoAudit where
  premises : TobaccoLaw.Premises
  storageOnly : Bool := false
  agencyExemption : Bool := false
  successor : TobContinuity := .fresh
  registeredSameBusinessRemainingPaidPeriod : Bool := false
  specialReturnPaid : Bool := false
  pastPeriod : Bool := false
  willful : Bool := false
  approvedBond : Bool := false
  inadequateBond : Bool := false
  hasPermit : Bool := false
  noticeOpportunity : Bool := false
  inadequateSite : Bool := false
  insufficientCapacity : Bool := false
  likelyBreach : Bool := false
  felonyProceedingRisk : Bool := false
  qualifyingFelony : Bool := false
  materialFalsehood : Bool := false
  badFaith : Bool := false
  permitBreach : Bool := false
  heard : Bool := false
  noCauseShown : Bool := false
  lottery : Bool := false
  improperImage : Bool := false
  packageExemption : Bool := false
  packageDefect : Bool := false
  -- Completed conduct, including removal, with the specified mental finding.
  afterRemoval : Bool := false
  possesses : Bool := false
  fraud : Bool := false
  unpaidRemoval : Bool := false
  diverted : Bool := false
  directConsumerFromProper : Bool := false
  agencyFoundOtherViolation : Bool := false
  usExportLabel : Bool := false
  shippedToPR : Bool := false
  domesticSaleWithoutAuthorizedRepacking : Bool := false
  transferOutside5704 : Bool := false
  reimportOutside5704 : Bool := false
  exportConduct : TobExportAct := .absent
  relanded : Bool := false
  excepted5704bd : Bool := false
  qualifyingPersonalEntryIncludingTimelySurrender : Bool := false
  consumerOrderedRemotely : Bool := false
  consumerDeliverySale : Bool := false
  inBusiness : Bool := false
  recordBreach : Bool := false
  taxBreach : Bool := false
  removalBreach : Bool := false
  breach5752 : Bool := false
  property7302 : Bool := false
  unpaidWhenDueCents : Nat := 0
  articleTaxCents : Nat := 0
  listedAlternative : Bool := false
  deriving Repr, ToJson, FromJson
structure TobaccoDecision where
  chargeable : Nat
  specialDollarsTimes12 : Nat
  continuity : Bool
  willfulTradeDefault : Bool
  bondNeeded : Bool
  permitNeeded : Bool
  refuse : Bool
  order : Bool
  suspendOrRevoke : Bool
  personal : Bool
  violation5751 : Bool
  violation5754 : Bool
  taxOnPossessorCents : Nat
  civil : TobaccoLaw.Assessment
  felony : Bool
  otherBreach : Bool
  relandingForfeit : Bool
  forfeitArticles : Bool
  unqualified : Bool
  seizePersonal : Bool
  deriving Repr, DecidableEq, ToJson
def tobaccoSiteDecision (x : TobaccoAudit) : TobaccoDecision :=
  let continuity := x.successor != .fresh && x.registeredSameBusinessRemainingPaidPeriod
  let exempt := continuity || x.storageOnly || x.agencyExemption
  let p := x.premises
  let base := (TobaccoLaw.occupation p).getD ⟨0,0,0⟩
  let n := if exempt then 0 else base.chargeable
  let amount := if exempt then 0 else base.dollarsTimes12
  let defaults := x.inBusiness && n > 0 && !x.specialReturnPaid
  let bond := p.pursuits.any TobaccoLaw.taxedTrade
  let permit := p.pursuits.any TobaccoLaw.licensedTrade
  let refuse := x.noticeOpportunity && p.pursuits.any (fun t => TobaccoLaw.refusal
    (t,x.inadequateSite,x.insufficientCapacity,x.likelyBreach || x.felonyProceedingRisk,x.qualifyingFelony,x.materialFalsehood))
  let reason := x.badFaith || x.permitBreach || x.materialFalsehood || x.inadequateSite ||
    x.felonyProceedingRisk || x.qualifyingFelony
  let order := TobaccoLaw.hearingOrder (x.hasPermit,reason,x.heard,x.noCauseShown)
  let broken := x.packageDefect && !x.packageExemption
  let bad := x.afterRemoval && (if x.fraud then x.unpaidRemoval || x.diverted || broken
    else broken && !x.directConsumerFromProper)
  let possessor := bad && x.fraud && x.possesses
  let exportCase : TobaccoLaw.Offense :=
    ⟨false,x.unpaidWhenDueCents,x.exportConduct != .absent,x.excepted5704bd,
     x.qualifyingPersonalEntryIncludingTimelySurrender,x.consumerOrderedRemotely || x.consumerDeliverySale,
     x.articleTaxCents,x.listedAlternative⟩
  let personal := TobaccoLaw.personal exportCase
  let label := x.usExportLabel && !personal &&
    (x.transferOutside5704 || x.reimportOutside5704 || x.domesticSaleWithoutAuthorizedRepacking)
  let listed := p.pursuits.any (fun t => t != .processor && t != .processedImporter)
  let licenseDefect := x.inBusiness && ((bond && !x.approvedBond) || (permit && !x.hasPermit))
  let unauthorized := x.inBusiness && p.pursuits.any (fun t => t != .processor && t != .processedImporter &&
    ((TobaccoLaw.taxedTrade t && !x.approvedBond) || (TobaccoLaw.licensedTrade t && !x.hasPermit)))
  let offense := x.recordBreach || x.taxBreach || x.removalBreach
  let serious := x.fraud && (unauthorized || offense || bad || x.breach5752)
  let breach := serious || licenseDefect || defaults || bad || label || offense || x.lottery ||
    x.improperImage || x.breach5752 || x.agencyFoundOtherViolation
  let a := TobaccoLaw.sanctions {exportCase with violationWithin5761a := breach && x.willful}
  ⟨n,amount,continuity,defaults && x.willful,bond,permit,refuse,order.1,order.2,personal,bad,label,
   if possessor then x.articleTaxCents else 0,a,serious,breach && !serious,
   x.relanded && a.exportViolationCents > 0,x.possesses && x.afterRemoval && (x.fraud || bad),unauthorized,
   x.inBusiness && listed && !licenseDefect && x.fraud && offense⟩
def examineTobacco (x : TobaccoAudit) : Option TobaccoDecision := do
  guard x.premises.assessment.valid2025
  return tobaccoSiteDecision x
def tobaccoLicense : TobaccoAudit :=
  { premises := TobaccoLaw.partnerFees 49999999, approvedBond := true, hasPermit := true }
def tobaccoEnforcement : TobaccoAudit :=
  {tobaccoLicense with
    exportConduct := .receiveSellOrReland, usExportLabel := true, relanded := true,
    fraud := true, afterRemoval := true, diverted := true, possesses := true, articleTaxCents := 20001 }
theorem tobacco_crosses_annual_group_limit :
    (tobaccoSiteDecision tobaccoLicense).specialDollarsTimes12 = 9000 ∧
    (tobaccoSiteDecision {tobaccoLicense with premises := TobaccoLaw.partnerFees 50000000}).specialDollarsTimes12 = 18000 :=
  by decide +kernel
theorem possession_and_export_assessment :
    let a := tobaccoSiteDecision tobaccoEnforcement
    a.taxOnPossessorCents = 20001 ∧ a.civil.exportViolationCents = 100005 ∧ a.felony = true :=
  by decide +kernel

def tobaccoBondRows (x : TobaccoAudit) : TradeRows :=
  let v := tobaccoSiteDecision x
  let ok (b : Bool) := traceIf b "Applicable"

  [[traceIf v.bondNeeded "File and maintain sufficient security"],
   [ok (v.bondNeeded && x.approvedBond), traceIf (v.bondNeeded && !x.approvedBond) "Business prohibited"],
   [traceIf (x.approvedBond && x.inadequateBond) "May cancel on notice"]]

def tobaccoApplicantRows (x : TobaccoAudit) : TradeRows :=
  let v := tobaccoSiteDecision x
  let ok (b : Bool) := traceIf b "Applicable"

  [[traceIf v.permitNeeded "Apply before commencing", traceIf v.refuse "May refuse after notice and hearing opportunity"],
   [ok x.inadequateSite],
   [ok x.insufficientCapacity],
   [traceIf v.permitNeeded "Screen applicant and listed principals"],
   [ok (x.likelyBreach || x.felonyProceedingRisk)],
   [ok x.qualifyingFelony],
   [ok x.materialFalsehood]]

def tobaccoPermitRows (x : TobaccoAudit) : TradeRows :=
  let v := tobaccoSiteDecision x
  let ok (b : Bool) := traceIf b "Applicable"

  [[traceIf v.permitNeeded "Require permit"],
   [traceIf v.order "Order stating facts and requiring cause"],
   [ok x.badFaith],
   [ok x.permitBreach],
   [ok x.materialFalsehood],
   [ok x.inadequateSite],
   [ok x.felonyProceedingRisk],
   [ok x.qualifyingFelony],
   [traceIf v.order "Order stating facts and requiring cause"],
   [traceIf v.suspendOrRevoke "Suspend or revoke"]]

def tobaccoLabelsRows (x : TobaccoAudit) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"

  [[traceIf (!x.packageExemption) "Prescribed package"],
   [traceIf (!x.packageExemption) "Prescribed marks and notices"],
   [traceIf x.lottery "Package prohibited"],
   [traceIf x.improperImage "Package prohibited"],
   [ok x.packageExemption]]

def tobaccoSiteTaxRows (x : TobaccoAudit) : TradeRows :=
  let v := tobaccoSiteDecision x
  let p := x.premises
  let tax (b : Bool) := ratioIf (b && v.chargeable > 0) v.specialDollarsTimes12 12

  [[tax true],
   [tax (p.pursuits.contains .maker)],
   [tax (p.pursuits.contains .paperTubeMaker)],
   [tax (p.pursuits.contains .warehouse)],
   [tax true],
   [valueIf (v.chargeable > 0) (TobaccoLaw.yearDollars p.adjustedPriorGroupReceiptsCents)],
   [ratioIf true p.adjustedPriorGroupReceiptsCents 100],
   [checkIf true "§448(c)(3)(B), (C)"],
   [valueIf (v.willfulTradeDefault) 5000, countIf v.willfulTradeDefault 24]]

def tobaccoSpecialPaymentRows (x : TobaccoAudit) : TradeRows :=
  let v := tobaccoSiteDecision x
  let p := x.premises
  let tax (b : Bool) := ratioIf (b && v.chargeable > 0) v.specialDollarsTimes12 12

  [[traceIf (v.chargeable > 0 && !x.specialReturnPaid) "Cannot commence"],
   [countIf (v.chargeable > 0) (TobaccoLaw.periodMonths p.assessment), tax true],
   [checkIf (v.chargeable > 0) "Prescribed return"],
   [traceIf (x.specialReturnPaid && !x.pastPeriod) "Issue stamp"]]

def tobaccoSpecialPlacesRows (x : TobaccoAudit) : TradeRows :=
  let v := tobaccoSiteDecision x
  let ok (b : Bool) := traceIf b "Applicable"

  [[countIf true v.chargeable],
   [countIf true v.chargeable],
   [traceIf (!x.storageOnly) "Each distinct additional place"],
   [ok x.storageOnly],
   [traceIf true "Aggregate contiguous premises of same proprietorship"],
   [ok (v.continuity && x.successor != .move)],
   [ok (v.continuity && x.successor == .survivor)],
   [ok (v.continuity && x.successor == .spouse)],
   [ok (v.continuity && x.successor == .receiver)],
   [ok (v.continuity && x.successor == .partner)],
   [traceIf v.continuity "No new tax on registered succession or move"],
   [ok x.agencyExemption]]

def removedTobaccoRows (x : TobaccoAudit) : TradeRows :=
  let v := tobaccoSiteDecision x
  let ok (b : Bool) := traceIf b "Applicable"
  let broken := x.packageDefect && !x.packageExemption
  let fraud := x.afterRemoval && x.fraud

  [[traceIf v.violation5751 "Prohibited conduct"],
   [ok (fraud && (x.unpaidRemoval || x.diverted))],
   [ok (fraud && x.unpaidRemoval)],
   [ok (fraud && x.diverted)],
   [ok (fraud && broken)],
   [ok (x.afterRemoval && !x.fraud && broken && !x.directConsumerFromProper)],
   [ratioIf (v.taxOnPossessorCents > 0) v.taxOnPossessorCents 100]]

def exportTobaccoRows (x : TobaccoAudit) : TradeRows :=
  let v := tobaccoSiteDecision x
  let ok (b : Bool) := traceIf b "Applicable"
  let exportLabel := x.usExportLabel && !v.personal

  [[ok exportLabel],
   [ok (exportLabel && x.transferOutside5704)],
   [ok (exportLabel && x.reimportOutside5704)],
   [ok (exportLabel && x.domesticSaleWithoutAuthorizedRepacking)],
   [traceIf exportLabel "Third-party packaging alteration does not remove restrictions"],
   [ok x.shippedToPR],
   [ok exportLabel],
   [ok v.personal],
   [checkIf v.violation5754 "§5761(c)"],
   [checkIf v.violation5754 "§5762(b)"],
   [checkIf v.violation5754 "§5761(c)"]]

def tobaccoAssessmentRows (x : TobaccoAudit) : TradeRows :=
  let v := tobaccoSiteDecision x
  let a := v.civil
  let ok (b : Bool) := traceIf b "Applicable"
  let delivered := x.consumerOrderedRemotely || x.consumerDeliverySale

  [[ratioIf (a.civilCents > 0) a.civilCents 100],
   [ratioIf (a.unpaidPenaltyTimes20Cents > 0) a.unpaidPenaltyTimes20Cents 2000],
   [ok x.excepted5704bd],
   [ok (x.exportConduct == .receiveSellOrReland)],
   [ok (x.exportConduct == .subsequent)],
   [ok (x.exportConduct == .aid)],
   [ratioIf (a.exportViolationCents > 0) a.exportViolationCents 100, traceIf v.relandingForfeit "Destroy relanded goods and forfeit conveyances"],
   [ok v.personal],
   [ok v.personal],
   [traceIf delivered "Personal-use exception excluded"],
   [traceIf delivered "Personal-use exception excluded"],
   [ok x.consumerOrderedRemotely],
   [ok x.consumerDeliverySale],
   [traceIf (a.exportViolationCents > 0 || a.unpaidPenaltyTimes20Cents > 0) "Collect as tax"],
   [checkIf true "§6656"]]

def tobaccoProceedingRows (x : TobaccoAudit) : TradeRows :=
  let v := tobaccoSiteDecision x
  let ok (b : Bool) := traceIf b "Applicable"

  [[valueIf v.felony 10000, countIf v.felony 60],
   [ok (x.fraud && v.unqualified)],
   [ok (x.fraud && x.recordBreach)],
   [ok (x.fraud && x.taxBreach)],
   [ok (x.fraud && x.removalBreach)],
   [ok (x.fraud && v.violation5751)],
   [ok (x.fraud && x.breach5752)],
   [valueIf v.felony 10000, countIf v.felony 60],
   [valueIf v.otherBreach 1000, countIf v.otherBreach 12]]

def seizedTobaccoRows (x : TobaccoAudit) : TradeRows :=
  let v := tobaccoSiteDecision x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok (v.forfeitArticles && x.fraud)],
   [ok (v.forfeitArticles && !x.fraud)],
   [traceIf v.seizePersonal "Covered business property"],
   [traceIf v.unqualified "Include rights in premises"],
   [checkIf x.property7302 "§7302"]]

def tobaccoRegulationCalcRule (k : String) (x : TobaccoAudit) : Option (Resolution TobaccoDecision) := do
  guard (["US:5711","US:5712","US:5713","US:5723","US:5731","US:5732","US:5733","US:5751","US:5754","US:5761","US:5762","US:5763"].contains k)
  let r ← examineTobacco x
  return .onlyWhen true r r

theorem tobaccoRegulationCalc_exact (k : String) (x : TobaccoAudit) (r : TobaccoDecision) :
    resolve (tobaccoRegulationCalcRule k) x = some r ↔ permits (tobaccoRegulationCalcRule k) x r :=
  prescribed_effect _ _ _

inductive TobaccoRegulationQuestion where
  | tobaccoBond (facts : TobaccoAudit)
  | tobaccoApplicant (facts : TobaccoAudit)
  | tobaccoPermit (facts : TobaccoAudit)
  | tobaccoLabels (facts : TobaccoAudit)
  | tobaccoSiteTax (facts : TobaccoAudit)
  | tobaccoSpecialPayment (facts : TobaccoAudit)
  | tobaccoSpecialPlaces (facts : TobaccoAudit)
  | removedTobacco (facts : TobaccoAudit)
  | exportTobacco (facts : TobaccoAudit)
  | tobaccoAssessment (facts : TobaccoAudit)
  | tobaccoProceeding (facts : TobaccoAudit)
  | seizedTobacco (facts : TobaccoAudit)
  deriving Repr, ToJson, FromJson

def tobaccoRegulationPlan : TobaccoRegulationQuestion → Plan TradeEffect
  | .tobaccoBond x => ⟨"US:5711",tobaccoBondRows x⟩
  | .tobaccoApplicant x => ⟨"US:5712",tobaccoApplicantRows x⟩
  | .tobaccoPermit x => ⟨"US:5713",tobaccoPermitRows x⟩
  | .tobaccoLabels x => ⟨"US:5723",tobaccoLabelsRows x⟩
  | .tobaccoSiteTax x => ⟨"US:5731",tobaccoSiteTaxRows x⟩
  | .tobaccoSpecialPayment x => ⟨"US:5732",tobaccoSpecialPaymentRows x⟩
  | .tobaccoSpecialPlaces x => ⟨"US:5733",tobaccoSpecialPlacesRows x⟩
  | .removedTobacco x => ⟨"US:5751",removedTobaccoRows x⟩
  | .exportTobacco x => ⟨"US:5754",exportTobaccoRows x⟩
  | .tobaccoAssessment x => ⟨"US:5761",tobaccoAssessmentRows x⟩
  | .tobaccoProceeding x => ⟨"US:5762",tobaccoProceedingRows x⟩
  | .seizedTobacco x => ⟨"US:5763",seizedTobaccoRows x⟩

abbrev tobaccoRegulationRule := readPlan tobaccoRegulationPlan
theorem tobaccoRegulation_cases (k : String) (x : TobaccoRegulationQuestion) (v : Judgments TradeEffect) :
    resolve (tobaccoRegulationRule k) x = some v ↔ permits (tobaccoRegulationRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
