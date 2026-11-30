import TaxLaw.MarketEntries
import TaxLaw.DirectoryDuties
import TaxLaw.ForfeitureClaims
import TaxLaw.StampCredit
import TaxLaw.TradeViolations
import TaxLaw.CaliforniaExciseDistribution

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
namespace StampCaseJson
deriving instance ToJson for Stamped.Disposal
end StampCaseJson

structure ExciseLicenseReview where
  equivalentCigarettes : Nat := 0
  unmarked : Nat := 0
  tobaccoCents : Nat := 0
  priorFiveYears : Nat := 0
  postedPlaces : Nat := 0
  postedDays : Nat := 0
  stampCount : Nat := 0
  counterfeitEquivalent : Nat := 0
  investigationCostDollars : Nat := 0
  retailCalifornia : Bool := false
  pactCigarette : Bool := false
  nonCigarTobacco : Bool := false
  licensedLawfulBusiness : Bool := false
  remoteOrder : Bool := false
  remoteDelivery : Bool := false
  physicallyPresent : Bool := false
  vendorAssisted : Bool := false
  indianCountry : Bool := false
  outsideStateRoute : Bool := false
  jenkins : Bool := false
  permitted : Bool := false
  escrow : Bool := false
  stateAndLocal : Bool := false
  requiredReport : Bool := false
  submittedReport : Bool := false
  vendingLawful : Bool := false
  distributorPlaceReader : Bool := false
  dateReader : Bool := false
  denominationReader : Bool := false
  approvedStampMethod : Bool := false
  applied : Bool := false
  timelyApplied : Bool := false
  requiredOnPackage : Bool := false
  federalLabelBreach : Bool := false
  exportOnly : Bool := false
  altered : Bool := false
  violation5754 : Bool := false
  participatingMark : Bool := false
  otherImporter : Bool := false
  boardFinding : Bool := false
  changedElection : Bool := false
  goodCause : Bool := false
  businessPremises : Bool := false
  evasionOrMSAEvidence : Bool := false
  credentials : Bool := false
  reasonableConduct : Bool := false
  refusal : Bool := false
  boardSeized : Bool := false
  taxFreeSaleIntent : Bool := false
  machineLoaded : Bool := false
  directoryViolation : Bool := false
  division86Forfeiture : Bool := false
  flavoredDefinition : Bool := false
  money : Bool := false
  unsalable : Bool := false
  servedAll : Bool := false
  noticeContent : Bool := false
  destructionRecord : Bool := false
  auctionTimePlace : Bool := false
  electronicAuthenticated : Bool := false
  additionalReportRequested : Bool := false
  agencyAuthorized : Bool := false
  falseStamps : Bool := false
  removedPaidStamps : Bool := false
  licensedUnusedStampRoll : Bool := false
  coveredStampDeal : Bool := false
  courtKnowingUnmarked : Bool := false
  licensedPremarkStock : Bool := false
  conviction : Bool := false
  commercialCounterfeit : Bool := false
  falseLabelOrMarks : Bool := false
  affordabilityConsidered : Bool := false
  consultedBoard : Bool := false
  fundRemains : Bool := false
  roadTransport : Bool := false
  missingMandatoryDocument : Bool := false
  provenIntent : Bool := false
  otherConviction : Bool := false
  courtCosts : Bool := false
  day : California.Date := ⟨2025,1,1⟩
  importDate : Option California.Date := none
  electionDay : Option California.Date := none
  seizureNotice : Option California.Date := none
  publication : Option California.Date := none
  seller : Option DistributorStatement := none
  invoice : Option Stamped.StampLine := none
  deriving Repr, FromJson, ToJson

structure DistributorDecisions where
  consumer : Bool
  delivery : Bool
  face : Bool
  violation : Bool
  civilRange : Option (Nat × Nat)
  byDepartment : Bool
  readable : Bool
  bannedImport : Bool
  barred : Bool
  revoke : Bool
  unfair : Bool
  mayChange : Bool
  payments : Option Stamped.CreditTerms
  inspection : Bool
  transitBreach : Bool
  aggravated : Bool
  transitMaximum : Option Nat
  taxFreeOffense : Bool
  forfeited : Bool
  disposal : Option Stamped.Disposal
  websiteThrough : Option California.Date
  claimThrough : Option California.Date
  auctionNoticed : Bool
  stampFine : Option Nat
  counterfeitFine : Option Nat
  unmarkedSanctions : Option (Nat × Nat × Nat × Nat)
  historicalFundDollars : Nat
  prosecutionCost : Nat
  deriving Repr, DecidableEq, ToJson

def decideDistributor (x : ExciseLicenseReview) : DistributorDecisions :=
  let d := x.seller.map postDistribution
  let covered := x.day.valid && x.retailCalifornia && (x.pactCigarette || x.nonCigarTobacco)
  let consumer := covered && !x.licensedLawfulBusiness
  let delivery := consumer && (x.remoteOrder || x.remoteDelivery)
  let face := x.physicallyPresent && !delivery
  let violation := Stamped.retailViolation covered (face && x.vendorAssisted) delivery
    x.jenkins x.permitted x.escrow x.stateAndLocal (!x.requiredReport || x.submittedReport) x.vendingLawful
  let rejectedImport := x.violation5754 && x.importDate.any (fun t => t.valid && t.stamp > 20000101)
  let blocked := Stamped.barred x.federalLabelBreach x.exportOnly x.altered rejectedImport (x.participatingMark && x.otherImporter)
  let improper := (blocked && x.applied) || (x.requiredOnPackage && !(x.applied && x.timelyApplied))
  let allowedFrequency := !x.changedElection || x.goodCause ||
    x.electionDay.any (fun t => t.valid && (Procedure.months t 12).stamp ≤ x.day.stamp)
  let mover := d.any (·.transporter)
  let transit := Stamped.transitDuties (mover && x.roadTransport) x.unmarked x.tobaccoCents &&
    x.missingMandatoryDocument
  let high := transit && x.provenIntent && (x.unmarked ≥ 40000 || x.tobaccoCents ≥ 500000)
  let taxOffense := x.taxFreeSaleIntent && (x.unmarked > 0 || x.tobaccoCents > 0)
  let counterfeit := x.commercialCounterfeit && x.falseLabelOrMarks
  let seized := x.boardSeized && (transit || taxOffense || x.machineLoaded || (x.applied && blocked) ||
    x.directoryViolation || x.division86Forfeiture || counterfeit)
  let kind := if x.directoryViolation then Stamped.Kind.listing
    else if taxOffense && x.unmarked > 0 then .nonpaidCigarettes
    else if x.division86Forfeiture || counterfeit then .businessCodeMandatory
    else if x.money then .money else .other
  let announce := seized && Stamped.announce x.equivalentCigarettes
  let prohibited := x.coveredStampDeal && (x.falseStamps || (x.removedPaidStamps && !x.licensedUnusedStampRoll))
  let supplements := Stamped.supplemental x.courtKnowingUnmarked x.licensedPremarkStock x.conviction x.unmarked
  let historical := x.day.valid && 20030101 ≤ x.day.stamp && x.day.stamp < 20060101
  { consumer := consumer
    delivery := delivery
    face := face
    violation := violation
    civilRange := if violation then some (Stamped.tier5 x.priorFiveYears) else none
    byDepartment := x.day.valid && x.day.year ≥ 2026
    readable := x.distributorPlaceReader && x.dateReader && x.denominationReader && x.approvedStampMethod
    bannedImport := rejectedImport
    barred := blocked
    revoke := improper && x.boardFinding
    unfair := blocked && x.applied
    mayChange := allowedFrequency
    payments := (x.invoice.filter fun _ => allowedFrequency).bind (fun p => (Stamped.terms p).toOption)
    inspection := (x.businessPremises || x.evasionOrMSAEvidence) && x.credentials && x.reasonableConduct
    transitBreach := transit
    aggravated := high
    transitMaximum := if transit then some (if high then 25000 else 1000) else none
    taxFreeOffense := taxOffense
    forfeited := seized
    disposal := if seized then some (Stamped.disposition kind x.unsalable) else none
    websiteThrough := (x.seizureNotice.filter fun t => announce && t.valid).map (fun t => Procedure.months t 6)
    claimThrough := if seized then Stamped.claimDue x.seizureNotice x.publication else none
    auctionNoticed := x.postedPlaces ≥ 3 && 5 ≤ x.postedDays && x.postedDays ≤ 10 && x.auctionTimePlace
    stampFine := if prohibited then some (Stamped.fineScale 2000 x.stampCount) else none
    counterfeitFine := if counterfeit then some (Stamped.fineScale 400 x.counterfeitEquivalent) else none
    unmarkedSanctions := supplements
    historicalFundDollars := if historical then (supplements.map (fun t => t.2.2.1+t.2.2.2)).getD 0 else 0
    prosecutionCost := if (x.conviction || x.otherConviction) && x.courtCosts then x.investigationCostDollars else 0 }

def applyDecideDistributor (x : ExciseLicenseReview) := some (decideDistributor x)
def noticeThreshold (n : Nat) : ExciseLicenseReview :=
  {equivalentCigarettes := n, boardSeized := true, unmarked := n, taxFreeSaleIntent := true,
   seizureNotice := some ⟨2025,2,14⟩, courtKnowingUnmarked := true, conviction := true,
   day := ⟨2025,2,14⟩, invoice := some (Stamped.account .twice false)}

theorem licensed_stock_and_publication :
    (decideDistributor (noticeThreshold 12199)).websiteThrough = none ∧
    (decideDistributor (noticeThreshold 12200)).websiteThrough = some ⟨2025,8,14⟩ ∧
    (decideDistributor (noticeThreshold 201)).unmarkedSanctions = some (25000,12,100,100) ∧
    (decideDistributor (noticeThreshold 201)).historicalFundDollars = 0 ∧
    (decideDistributor {noticeThreshold 201 with licensedPremarkStock := true}).unmarkedSanctions = none := by decide +kernel

def stampsInspection30162Rows (x : ExciseLicenseReview) : TradeRows :=
  let v := decideDistributor x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok v.readable],
   [ok x.distributorPlaceReader],
   [ok x.dateReader],
   [ok x.denominationReader],
   [ok x.approvedStampMethod],
   [dateIf true ⟨2005,1,1⟩]]

def stampsInspection30163Rows (x : ExciseLicenseReview) : TradeRows :=
  let v := decideDistributor x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok (x.requiredOnPackage && x.applied && x.timelyApplied)],
   [ok v.barred],
   [ok x.federalLabelBreach],
   [ok x.exportOnly],
   [ok x.altered],
   [ok v.bannedImport],
   [ok (x.participatingMark && x.otherImporter)],
   [ok x.participatingMark],
   [ok v.revoke],
   [ok v.unfair]]

def stampsInspection30168Rows (x : ExciseLicenseReview) : TradeRows :=
  let v := decideDistributor x
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let deadline (f : Stamped.Frequency) := day ((v.payments.filter (fun _ => x.invoice.any (fun z => z.frequency == f && !z.authorizedNoExtra))).map (·.installment1))

  [[centProjection v.payments (fun z => z.firstCents)],
   [ok v.mayChange],
   [deadline .monthly],
   [deadline .twice, centProjection v.payments (·.secondCents), day (v.payments.bind (·.installment2))],
   [deadline .weekly],
   [day ((v.payments.filter (fun _ => x.invoice.any (·.authorizedNoExtra))).map (·.installment1))]]

def stampsInspection30435Rows (x : ExciseLicenseReview) : TradeRows :=
  let v := decideDistributor x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok v.inspection],
   [ok (x.businessPremises || x.evasionOrMSAEvidence)],
   [ok x.reasonableConduct],
   [ok (v.inspection && x.refusal)]]

def stampsInspection30436Rows (x : ExciseLicenseReview) : TradeRows :=
  let v := decideDistributor x
  let ok (b : Bool) := traceIf b "Applicable"
  let seized := v.forfeited

  [[ok seized],
   [ok v.transitBreach],
   [ok v.taxFreeOffense],
   [ok x.machineLoaded],
   [ok v.unfair],
   [ok x.directoryViolation]]

def stampsInspection30437Rows (x : ExciseLicenseReview) : TradeRows :=
  let v := decideDistributor x
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let seized := v.forfeited

  [[day v.claimThrough],
   [ok (seized && x.servedAll)],
   [day v.websiteThrough],
   [ok (seized && !Stamped.announce x.equivalentCigarettes)],
   [ok x.noticeContent]]

def stampsInspection30449Rows (x : ExciseLicenseReview) : TradeRows :=
  let v := decideDistributor x
  let ok (b : Bool) := traceIf b "Applicable"
  let seized := v.forfeited

  [[ok (seized && v.auctionNoticed)],
   [ok (seized && x.directoryViolation)],
   [ok (seized && v.taxFreeOffense && x.unmarked > 0)],
   [ok (seized && x.division86Forfeiture)],
   [ok x.destructionRecord, traceIf seized "Money and auction proceeds to General Fund"],
   [ok x.flavoredDefinition]]

def stampsInspection30454Rows (x : ExciseLicenseReview) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok x.agencyAuthorized],
   [ok x.additionalReportRequested],
   [ok x.electronicAuthenticated]]

def stampsInspection30474Rows (x : ExciseLicenseReview) : TradeRows :=
  let v := decideDistributor x
  let ok (b : Bool) := traceIf b "Applicable"

  [[cashProjection v.unmarkedSanctions (fun z => z.1)],
   [cashProjection v.unmarkedSanctions (fun z => z.2.2.1), cashProjection v.unmarkedSanctions (fun z => z.2.2.2)],
   [ok x.licensedPremarkStock]]

def stampsInspection30475Rows (x : ExciseLicenseReview) : TradeRows :=
  let v := decideDistributor x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok v.transitBreach, cashProjection v.transitMaximum Int.ofNat],
   [ok v.aggravated]]

def stampsInspection30482Rows (x : ExciseLicenseReview) : TradeRows :=
  let v := decideDistributor x
  let val (b : Bool) (n : Nat) := valueIf b n

  [[val x.courtCosts v.prosecutionCost],
   [traceIf (v.prosecutionCost > 0) "Cigarette Tax Fund"]]

def stampsInspection30101_7Rows (x : ExciseLicenseReview) : TradeRows :=
  let v := decideDistributor x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let violation := v.violation
  let civil (i : Nat) := cashProjection (v.civilRange.filter fun _ => i == min 4 x.priorFiveYears) (fun z => z.2)
  let agency := if v.byDepartment then "CDTFA" else "Statutory text names the board"

  [[traceIf v.consumer "Surtax, sales, escrow and PACT compliance"],
   [ok (x.vendorAssisted && v.face)],
   [ok x.retailCalifornia],
   [ok x.pactCigarette],
   [ok v.consumer],
   [ok v.delivery],
   [ok x.remoteOrder],
   [ok x.remoteDelivery],
   [ok v.delivery],
   [ok v.face],
   [ok x.indianCountry],
   [ok (x.indianCountry || x.outsideStateRoute)],
   [ok x.nonCigarTobacco],
   [ok (v.delivery && !violation)],
   [ok x.jenkins],
   [ok x.permitted],
   [ok x.escrow],
   [ok x.stateAndLocal],
   [ok (!x.requiredReport || x.submittedReport)],
   [val violation 5000, countIf violation 12],
   [traceIf violation agency],
   [cashProjection v.civilRange (fun z => z.1)],
   [civil 0],
   [civil 1],
   [civil 2],
   [civil 3],
   [civil 4],
   [ok x.vendingLawful],
   [traceIf x.retailCalifornia "Other state obligations cumulative"],
   [traceIf x.retailCalifornia agency],
   [traceIf violation "Severability"]]

def stampsInspection30473_5Rows (x : ExciseLicenseReview) : TradeRows :=
  let v := decideDistributor x
  let ok (b : Bool) := traceIf b "Applicable"
  let stamp (b : Bool) := cashProjection (v.stampFine.filter fun _ => b) Int.ofNat

  [[stamp (x.stampCount < 2000)],
   [stamp (x.stampCount ≥ 2000)],
   [ok (x.removedPaidStamps && !x.licensedUnusedStampRoll)],
   [traceIf (v.stampFine.isSome && x.boardSeized) "Destroy seized stamps"]]

def stampsInspection30474_1Rows (x : ExciseLicenseReview) : TradeRows :=
  let v := decideDistributor x
  let ok (b : Bool) := traceIf b "Applicable"
  let seized := v.forfeited
  let goods (b : Bool) := cashProjection (v.counterfeitFine.filter fun _ => b) Int.ofNat

  [[ok v.counterfeitFine.isSome],
   [goods (x.counterfeitEquivalent < 400)],
   [goods (x.counterfeitEquivalent ≥ 400)],
   [ok x.affordabilityConsidered],
   [ok x.falseLabelOrMarks],
   [ok (v.counterfeitFine.isSome && seized)]]

def stampsInspection30474_5Rows (x : ExciseLicenseReview) : TradeRows :=
  let v := decideDistributor x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let past := x.day.valid && 20030101 ≤ x.day.stamp && x.day.stamp < 20060101

  [[ok past],
   [traceIf past "Revenue loss finding"],
   [traceIf past "Local grants"],
   [val past v.historicalFundDollars],
   [ok x.consultedBoard],
   [ok past],
   [ok (x.day.stamp < 20061201 || x.fundRemains)]]

def stampLicensingCalcRule (k : String) (x : ExciseLicenseReview) : Option (Resolution DistributorDecisions) := do
  guard (["CA:30162@RTC30162.20028812","CA:30163@RTC30163.2000181","CA:30168@RTC30168.200650116","CA:30435@RTC30435.200650119","CA:30436@RTC30436.200389013","CA:30437@RTC30437.20048210","CA:30449@RTC30449.20244626","CA:30454@RTC30454.202143228","CA:30474@RTC30474.201172718","CA:30475@RTC30475.200650123","CA:30482@RTC30482.200389020","CA:30101.7@RTC30101.7.20254625","CA:30473.5@RTC30473.5.20166622","CA:30474.1@RTC30474.1.200650122","CA:30474.5@RTC30474.5.20026871"].contains k)
  let r ← applyDecideDistributor x
  return .onlyWhen true r r

theorem stampLicensingCalc_exact (k : String) (x : ExciseLicenseReview) (r : DistributorDecisions) :
    resolve (stampLicensingCalcRule k) x = some r ↔ permits (stampLicensingCalcRule k) x r :=
  prescribed_effect _ _ _

inductive StampLicensingQuestion where
  | stampsInspection30162 (facts : ExciseLicenseReview)
  | stampsInspection30163 (facts : ExciseLicenseReview)
  | stampsInspection30168 (facts : ExciseLicenseReview)
  | stampsInspection30435 (facts : ExciseLicenseReview)
  | stampsInspection30436 (facts : ExciseLicenseReview)
  | stampsInspection30437 (facts : ExciseLicenseReview)
  | stampsInspection30449 (facts : ExciseLicenseReview)
  | stampsInspection30454 (facts : ExciseLicenseReview)
  | stampsInspection30474 (facts : ExciseLicenseReview)
  | stampsInspection30475 (facts : ExciseLicenseReview)
  | stampsInspection30482 (facts : ExciseLicenseReview)
  | stampsInspection30101_7 (facts : ExciseLicenseReview)
  | stampsInspection30473_5 (facts : ExciseLicenseReview)
  | stampsInspection30474_1 (facts : ExciseLicenseReview)
  | stampsInspection30474_5 (facts : ExciseLicenseReview)
  deriving Repr, ToJson, FromJson

def stampLicensingPlan : StampLicensingQuestion → Plan TradeEffect
  | .stampsInspection30162 x => ⟨"CA:30162@RTC30162.20028812",stampsInspection30162Rows x⟩
  | .stampsInspection30163 x => ⟨"CA:30163@RTC30163.2000181",stampsInspection30163Rows x⟩
  | .stampsInspection30168 x => ⟨"CA:30168@RTC30168.200650116",stampsInspection30168Rows x⟩
  | .stampsInspection30435 x => ⟨"CA:30435@RTC30435.200650119",stampsInspection30435Rows x⟩
  | .stampsInspection30436 x => ⟨"CA:30436@RTC30436.200389013",stampsInspection30436Rows x⟩
  | .stampsInspection30437 x => ⟨"CA:30437@RTC30437.20048210",stampsInspection30437Rows x⟩
  | .stampsInspection30449 x => ⟨"CA:30449@RTC30449.20244626",stampsInspection30449Rows x⟩
  | .stampsInspection30454 x => ⟨"CA:30454@RTC30454.202143228",stampsInspection30454Rows x⟩
  | .stampsInspection30474 x => ⟨"CA:30474@RTC30474.201172718",stampsInspection30474Rows x⟩
  | .stampsInspection30475 x => ⟨"CA:30475@RTC30475.200650123",stampsInspection30475Rows x⟩
  | .stampsInspection30482 x => ⟨"CA:30482@RTC30482.200389020",stampsInspection30482Rows x⟩
  | .stampsInspection30101_7 x => ⟨"CA:30101.7@RTC30101.7.20254625",stampsInspection30101_7Rows x⟩
  | .stampsInspection30473_5 x => ⟨"CA:30473.5@RTC30473.5.20166622",stampsInspection30473_5Rows x⟩
  | .stampsInspection30474_1 x => ⟨"CA:30474.1@RTC30474.1.200650122",stampsInspection30474_1Rows x⟩
  | .stampsInspection30474_5 x => ⟨"CA:30474.5@RTC30474.5.20026871",stampsInspection30474_5Rows x⟩

abbrev stampLicensingRule := readPlan stampLicensingPlan
theorem stampLicensing_cases (k : String) (x : StampLicensingQuestion) (v : Judgments TradeEffect) :
    resolve (stampLicensingRule k) x = some v ↔ permits (stampLicensingRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
