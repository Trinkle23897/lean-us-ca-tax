import TaxLaw.MarketEntries
import TaxLaw.CaliforniaInsurerBills
import TaxLaw.CarrierReturns
import TaxLaw.DirectPolicy
import TaxLaw.CarrierReview
import TaxLaw.CarrierRefund
import TaxLaw.CarrierEnforce

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
namespace ClaimDataForCarriers
deriving instance Repr, ToJson, FromJson for Insurers.Signer, Insurers.Accrual
deriving instance DecidableEq for Insurers.Motor
end ClaimDataForCarriers

structure InsurerRequests where
  foreignResident : Bool := false
  alien : Bool := false
  underOathOrDeclared : Bool := false
  surplusBroker : Bool := false
  lines : List Insurers.BusinessLine := []
  delinquent : Insurers.Debt := ⟨0,0,0⟩
  paidCents : Nat := 0
  unpaidCostsCents : Nat := 0
  brokerCollectionsUnpaid : Nat := 0
  insurerComputed : Option Nat := none
  soldToPay : Bool := false
  powersSuspendedOrRightsLost : Bool := false
  officialDelinquencyCertificate : Bool := false
  certifiedIllegalAssessmentCents : Nat := 0
  annual : Option PremiumInsurerInputs := none
  signer : Option Insurers.Signer := none
  exam : Option Insurers.ReviewCase := none
  payment : Option Insurers.Pay := none
  license : Option Insurers.License := none
  claim : Option Insurers.Demand := none
  accrual : Option Insurers.Accrual := none
  direct : Option Insurers.DirectCase := none
  deriving Repr, FromJson, ToJson

structure CarrierProceedings where
  returnsDue : List (Insurers.BusinessLine × Nat)
  signatureOK : Bool
  balance : Option Nat
  reviewed : Option Insurers.ExamResult
  tellInsurer : Bool
  remaining : Insurers.Debt
  secured : Nat
  removalBlocked : Bool
  late : Option Insurers.PaidLate
  status : Option Insurers.Authority
  refund : Option Insurers.Proceeds
  interest : Option (California.Date × California.Date × Nat × Nat)
  both : Option Insurers.Excise
  deriving Repr, DecidableEq, ToJson

def insuranceAdministration (x : InsurerRequests) : CarrierProceedings :=
  let balance := x.annual.bind fun b => do
    let r := insuranceAnnual2025 b
    let bill ← r.bill
    guard (b.deposits.isNone || r.calendar.isSome)
    return bill.netAnnualCents - (b.deposits.map (·.quarterlyPrincipalPaidCents)).getD 0
  let debt := Insurers.delinquencies x.delinquent x.paidCents
  { returnsDue := Insurers.forms 2025 x.lines
    signatureOK := x.signer.any (Insurers.validSigner x.foreignResident x.alien x.underOathOrDeclared)
    balance := balance
    reviewed := x.exam.bind fun a => (Insurers.assess a).toOption
    tellInsurer := !x.surplusBroker && x.insurerComputed.any (fun n => x.exam.any (fun e => n != e.proposed.reportedAndIfInsurerAssessedCents))
    remaining := debt
    secured := Insurers.securedAmount x.surplusBroker debt.tax x.brokerCollectionsUnpaid
    removalBlocked := Insurers.blockedRemoval (Insurers.totalDebt debt + x.unpaidCostsCents) x.soldToPay
    late := x.payment.bind fun t => (Insurers.lateCharge t).toOption
    status := x.license.map (Insurers.licenseCase)
    refund := x.claim.map (Insurers.proceeds)
    interest := x.accrual.map (Insurers.refundInterest x.surplusBroker)
    both := x.direct.bind fun t => (Insurers.nonadmitted t).toOption }

def applyInsuranceAdministration (x : InsurerRequests) := some (insuranceAdministration x)
def insurerDecisions (petitionDays : Nat) : InsurerRequests :=
  { exam := some (Insurers.hearingDemo petitionDays), direct := some (Insurers.across .headquartersHere),
    lines := [.other], annual := some (carrierBooks 2000000),
    paidCents := 30, delinquent := ⟨10,50,1000⟩ }

theorem insurer_deficiency_clock_and_priority :
    (insuranceAdministration (insurerDecisions 30)).reviewed.bind (·.finalAndPayableDaysFromNotice) = some 105 ∧
    (insuranceAdministration (insurerDecisions 31)).reviewed.bind (·.finalAndPayableDaysFromNotice) = some 30 ∧
    (insuranceAdministration (insurerDecisions 30)).remaining = ⟨0,30,1000⟩ := by decide +kernel

def carrierReturn12301Rows (x : InsurerRequests) : TradeRows :=
  let due (sea : Bool) := dateIf (x.lines.any (fun l => (l == .ocean) == sea)) (if sea then ⟨2026,6,15⟩ else ⟨2026,4,1⟩)

  [[due false, due true],
   [dateIf true ⟨2013,7,1⟩]]

def carrierReturn12302Rows (x : InsurerRequests) : TradeRows :=
  let v := insuranceAdministration x
  let ok (b : Bool) := traceIf b "Applicable"
  let line (t : Insurers.BusinessLine) := ok (x.lines.contains t)

  [[countIf true v.returnsDue.length],
   [line .lifeWithOrWithoutDisability],
   [line .ocean],
   [line .title],
   [line .other],
   [dateIf true ⟨2013,7,1⟩]]

def carrierReturn12303Rows (x : InsurerRequests) : TradeRows :=
  let v := insuranceAdministration x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok v.signatureOK],
   [dateIf true ⟨2013,7,1⟩]]

def carrierReturn12304Rows (x : InsurerRequests) : TradeRows :=


  [[traceIf (!x.lines.isEmpty) "Furnish forms on application and require timely filing regardless of delivery"],
   [dateIf true ⟨2013,7,1⟩]]

def carrierReturn12305Rows (x : InsurerRequests) : TradeRows :=
  let v := insuranceAdministration x

  [[traceIf (!x.lines.isEmpty) "Deliver duplicate to commissioner with remittance payable to Controller", centProjection v.balance id],
   [dateIf true ⟨2013,7,1⟩]]

def carrierReturn12307Rows (x : InsurerRequests) : TradeRows :=
  let v := insuranceAdministration x

  [[centProjection (v.late.filter fun _ => x.payment.any (fun t => t.operativeDueDay > t.originalDueDay)) (·.owedInterestCents)],
   [dateIf true ⟨2013,7,1⟩]]

def carrierReturn12412Rows (x : InsurerRequests) : TradeRows :=


  [[centProjection x.exam (fun z => z.proposed.reportedAndIfInsurerAssessedCents)],
   [dateIf true ⟨2013,7,1⟩]]

def carrierReturn12413Rows (x : InsurerRequests) : TradeRows :=
  let v := insuranceAdministration x
  let ok (b : Bool) := traceIf b "Applicable"

  [[traceIf x.exam.isSome "Notify commissioner and Controller", ok v.tellInsurer],
   [dateIf true ⟨2013,7,1⟩]]

def carrierReturn12421Rows (x : InsurerRequests) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok (x.exam.any (fun z => z.proposed.filedReturn))],
   [dateIf true ⟨2013,7,1⟩]]

def carrierReturn12422Rows (x : InsurerRequests) : TradeRows :=
  let proposed (k : Bool) := centProjection (x.exam.bind fun t => if x.surplusBroker == k && t.proposed.filedReturn then Insurers.proposal t.proposed else none) id

  [[proposed false],
   [proposed true],
   [dateIf true ⟨2013,7,1⟩]]

def carrierReturn12423Rows (x : InsurerRequests) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok (x.exam.any (fun z => !z.proposed.filedReturn && z.proposed.demandExpiredUnanswered && z.proposed.commissionerChoseEstimate))],
   [dateIf true ⟨2013,7,1⟩]]

def carrierReturn12427Rows (x : InsurerRequests) : TradeRows :=
  let v := insuranceAdministration x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok (v.reviewed.any (fun z => z.timelyService))],
   [dateIf true ⟨2013,7,1⟩]]

def carrierReturn12428Rows (x : InsurerRequests) : TradeRows :=
  let v := insuranceAdministration x
  let ok (b : Bool) := traceIf b "Applicable"
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)

  [[ok (v.reviewed.any (fun z => z.writtenPetitionTimely))],
   [num (v.reviewed.bind fun t => if !t.writtenPetitionTimely then t.finalAndPayableDaysFromNotice else none)],
   [dateIf true ⟨2013,7,1⟩]]

def carrierReturn12429Rows (x : InsurerRequests) : TradeRows :=
  let v := insuranceAdministration x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok (v.reviewed.any (fun z => z.oralHearingRequired))],
   [dateIf true ⟨2013,7,1⟩]]

def carrierReturn12431Rows (x : InsurerRequests) : TradeRows :=
  let v := insuranceAdministration x
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)

  [[num (v.reviewed.bind Insurers.ExamResult.finalAndPayableDaysFromNotice), centProjection (v.reviewed.bind Insurers.ExamResult.principalIfFinalCents) id],
   [dateIf true ⟨2013,7,1⟩]]

def carrierReturn12433Rows (x : InsurerRequests) : TradeRows :=
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)

  [[num (x.exam.bind Insurers.expires)],
   [dateIf true ⟨2013,7,1⟩]]

def carrierReturn12434Rows (x : InsurerRequests) : TradeRows :=
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)

  [[day (x.exam.filter (fun t => t.mailCompliant || t.personalService) |>.map (·.noticeMailedOrDelivered))],
   [dateIf true ⟨2013,7,1⟩]]

def carrierReturn12491Rows (x : InsurerRequests) : TradeRows :=
  let v := insuranceAdministration x
  let pay (b : Bool) (n : Nat) := ratioIf b n 100

  [[pay (!x.surplusBroker) v.secured],
   [pay x.surplusBroker v.secured],
   [pay x.surplusBroker x.brokerCollectionsUnpaid]]

def carrierReturn12493Rows (x : InsurerRequests) : TradeRows :=
  let v := insuranceAdministration x

  [[traceIf (v.secured > 0) "Judgment lien with effect of execution on all property and franchises"],
   [dateIf true ⟨2013,7,1⟩]]

def carrierReturn12494Rows (x : InsurerRequests) : TradeRows :=
  let v := insuranceAdministration x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok v.removalBlocked],
   [ok (Insurers.totalDebt v.remaining + x.unpaidCostsCents == 0)],
   [ok x.soldToPay],
   [dateIf true ⟨2013,7,1⟩]]

def carrierReturn12601Rows (x : InsurerRequests) : TradeRows :=
  let v := insuranceAdministration x
  let pay (b : Bool) (n : Nat) := ratioIf b n 100

  [[pay true (Insurers.totalDebt v.remaining)],
   [dateIf true ⟨2013,7,1⟩]]

def carrierReturn12602Rows (x : InsurerRequests) : TradeRows :=
  let v := insuranceAdministration x
  let ok (b : Bool) := traceIf b "Applicable"
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)

  [[ok (x.payment.any (fun z => Insurers.mustTransfer z.annualForThresholdCents))],
   [num (v.late.map (fun z => z.paidOn))],
   [centProjection v.late (fun z => z.methodPenaltyCents)],
   [ok (x.payment.any (fun z => Insurers.forgiveTransfer z.findings))],
   [ok (x.payment.any (fun z => z.findings.statementUnderPerjury))],
   [dateIf true ⟨2013,7,1⟩]]

def carrierReturn12631Rows (x : InsurerRequests) : TradeRows :=
  let v := insuranceAdministration x
  let charge (k : Insurers.Liability) := centProjection (v.late.filter fun _ => x.payment.any (fun p => p.kind == k)) (fun e => e.owedInterestCents + e.latePenaltyCents)

  [[charge .ordinary, charge .ocean, charge .retaliation],
   [dateIf true ⟨2013,7,1⟩]]

def carrierReturn12632Rows (x : InsurerRequests) : TradeRows :=
  let v := insuranceAdministration x
  let charge (k : Insurers.Liability) := centProjection (v.late.filter fun _ => x.payment.any (fun p => p.kind == k)) (fun e => e.owedInterestCents + e.latePenaltyCents)

  [[charge .deficiency],
   [dateIf true ⟨2013,7,1⟩]]

def carrierReturn12636Rows (x : InsurerRequests) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok (x.payment.any (fun z => Insurers.forgiveLate z.findings))],
   [ok (x.payment.any (fun z => z.findings.statementUnderPerjury))]]

def carrierReturn12679Rows (x : InsurerRequests) : TradeRows :=


  [[traceIf x.powersSuspendedOrRightsLost "Serve agents or officers authorized for suspended or forfeited insurer"],
   [dateIf true ⟨2013,7,1⟩]]

def carrierReturn12681Rows (x : InsurerRequests) : TradeRows :=
  let v := insuranceAdministration x
  let ok (b : Bool) := traceIf b "Applicable"
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let proof := x.officialDelinquencyCertificate && Insurers.totalDebt v.remaining > 0

  [[ok proof],
   [traceIf proof "Prima facie evidence of assessment"],
   [traceIf proof "Delinquency"],
   [pay proof (Insurers.totalDebt v.remaining)],
   [pay proof (Insurers.totalDebt v.remaining)],
   [traceIf proof "Compliance with assessment requirements"],
   [dateIf true ⟨2013,7,1⟩]]

def carrierReturn12801Rows (x : InsurerRequests) : TradeRows :=
  let v := insuranceAdministration x
  let listing := v.status.any (·.mustReport)

  [[dateIf listing ⟨2025,12,10⟩,dateIf listing ⟨2025,12,15⟩],
   [dateIf true ⟨2013,7,1⟩]]

def carrierReturn12951Rows (x : InsurerRequests) : TradeRows :=
  let pay (b : Bool) (n : Nat) := ratioIf b n 100

  [[pay true x.certifiedIllegalAssessmentCents,countIf (x.certifiedIllegalAssessmentCents > 0) (Insurers.publicationDays x.certifiedIllegalAssessmentCents),traceIf (x.certifiedIllegalAssessmentCents > 0) "Cancel and mail notice"],
   [dateIf true ⟨2013,7,1⟩]]

def carrierReturn12977Rows (x : InsurerRequests) : TradeRows :=
  let v := insuranceAdministration x
  let ok (b : Bool) := traceIf b "Applicable"
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)

  [[ok (v.refund.any (fun z => z.creditOrRefundAuthorized))],
   [centProjection v.refund (·.creditCents),centProjection v.refund (·.refundCents)],
   [num (v.refund.map (fun z => z.minimumPublicRecordDays))],
   [dateIf true ⟨2013,7,1⟩]]

def carrierReturn12983Rows (x : InsurerRequests) : TradeRows :=
  let v := insuranceAdministration x
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let claim (broker : Bool) := v.interest.filter (fun _ => x.surplusBroker == broker)
  let interest (broker : Bool) := centProjection (claim broker) (fun t => t.2.2.1 + t.2.2.2)
  let accruedFrom (broker : Bool) := day ((claim broker).map Prod.fst)
  let accruedTo (broker credit : Bool) := day ((claim broker).bind fun t => if x.accrual.any (fun a => a.credit == credit) then some t.2.1 else none)

  [[interest false],
   [accruedFrom false],
   [accruedTo false false],
   [accruedTo false true],
   [dateIf true ⟨2013,7,1⟩]]

def carrierReturn12984Rows (x : InsurerRequests) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok (x.accrual.any (fun z => z.disallowed12984))],
   [checkIf x.accrual.isSome "Deduct claimant waiver period on deferred action"],
   [dateIf true ⟨2013,7,1⟩]]

def carrierReturn13203Rows (x : InsurerRequests) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok x.direct.isSome],
   [ok x.direct.isSome],
   [ok (x.direct.any (fun z => z.placedThisQuarter.any Insurers.directPlacement))]]

def carrierReturn13210Rows (x : InsurerRequests) : TradeRows :=
  let v := insuranceAdministration x
  let ok (b : Bool) := traceIf b "Applicable"
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let policies := (x.direct.map (·.placedThisQuarter)).getD []
  let motor (kind : Insurers.Motor) := pay x.direct.isSome (((policies.filter (fun p => Insurers.directPlacement p && p.motorTransit == kind)).map Insurers.motorReduction).sum)

  [[fractionProjection v.both (fun p => (p.caBeforePaymentsCents,100))],
   [ok (policies.any fun t => !Insurers.directPlacement t)],
   [ok (policies.any (·.dueOrPaid1775_5))],
   [ok (policies.any (·.governedBy1760_5))],
   [ok (policies.any (·.dueOrPaid132))],
   [centProjection v.both (·.excessReturnsCarriedCents), centProjection v.both (·.excessReturnsRefundCents)],
   [centProjection v.both (fun z => z.caTaxablePremiumsCents)],
   [ok (policies.any fun t => Insurers.motorReduction t > 0)],
   [motor .headquartersHere],
   [motor .headquartersOutsideAndBranchHere]]

def carrierReturn13220Rows (x : InsurerRequests) : TradeRows :=
  let v := insuranceAdministration x
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)

  [[day (v.both.bind Insurers.Excise.returnAndPaymentNominal)],
   [centProjection v.both (fun z => z.caDueBeforePenaltyAndInterestCents)],
   [ok v.both.isSome],
   [centProjection v.both (fun z => z.caLatePaymentPenaltyCents)],
   [centProjection v.both (fun z => z.caFraudPenaltyCents)],
   [ok (v.both.any (fun z => z.refundAccruesInterestFromClaim))],
   [ok (x.direct.any (fun z => z.daysFromLaterOfFilingAndLastFilingDayToRefund ≤ 120))],
   [checkIf x.direct.isSome "Apply Part 10.2 refund limit from cancellation or reduction date"]]

def carrierReturn13222Rows (x : InsurerRequests) : TradeRows :=
  let v := insuranceAdministration x

  [[traceIf x.direct.isSome "Transmit collections to Treasurer for Insurance Tax Fund"],
   [centProjection v.both (fun z => z.excessReturnsRefundCents)]]

def carrierReturn12631_5Rows (x : InsurerRequests) : TradeRows :=
  let v := insuranceAdministration x
  let ok (b : Bool) := traceIf b "Applicable"
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)

  [[ok (v.late.any (fun z => z.interestDaily))],
   [ok (x.payment.any (fun z => Insurers.settlement z.method == z.nextBusinessDayAfterDue))],
   [ok (x.payment.any (fun z => z.allPenaltiesRelieved))],
   [ok (x.payment.any (fun z => z.dailyRequested))],
   [ratioIf (v.late.any (·.interestDaily)) 1 365],
   [num (x.payment.map (fun z => z.nextBusinessDayAfterDue))],
   [ok (x.payment.any (fun z => z.kind == .deficiency || z.kind == .estimated))],
   [ok (x.payment.any (fun z => z.method.electronic))]]

def carrierReturn12636_5Rows (x : InsurerRequests) : TradeRows :=
  let v := insuranceAdministration x
  let pay (b : Bool) (n : Nat) := ratioIf b n 100

  [[pay true (Insurers.totalDebt v.remaining)],
   [pay true (x.delinquent.interest - v.remaining.interest)],
   [pay true (x.delinquent.penalties - v.remaining.penalties)],
   [pay true (x.delinquent.tax - v.remaining.tax)],
   [dateIf true ⟨2013,7,1⟩]]

def carrierReturn12983_1Rows (x : InsurerRequests) : TradeRows :=
  let v := insuranceAdministration x
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let claim (broker : Bool) := v.interest.filter (fun _ => x.surplusBroker == broker)
  let interest (broker : Bool) := centProjection (claim broker) (fun t => t.2.2.1 + t.2.2.2)
  let accruedFrom (broker : Bool) := day ((claim broker).map Prod.fst)
  let accruedTo (broker credit : Bool) := day ((claim broker).bind fun t => if x.accrual.any (fun a => a.credit == credit) then some t.2.1 else none)

  [[interest true],
   [accruedFrom true],
   [accruedTo true false],
   [accruedTo true true]]

def insuranceProceedingCalcRule (k : String) (x : InsurerRequests) : Option (Resolution CarrierProceedings) := do
  guard (["CA:12301@RTC12301.20133331","CA:12302@RTC12302.20133334","CA:12303@RTC12303.20133337","CA:12304@RTC12304.20133340","CA:12305@RTC12305.20133343","CA:12307@RTC12307.20133346","CA:12412@RTC12412.20133349","CA:12413@RTC12413.20133352","CA:12421@RTC12421.20133355","CA:12422@RTC12422.20133358","CA:12423@RTC12423.20133361","CA:12427@RTC12427.20133364","CA:12428@RTC12428.20133367","CA:12429@RTC12429.20133370","CA:12431@RTC12431.20133373","CA:12433@RTC12433.20133376","CA:12434@RTC12434.20133379","CA:12491@RTC12491.2017561230","CA:12493@RTC12493.20133385","CA:12494@RTC12494.20133388","CA:12601@RTC12601.20133391","CA:12602@RTC12602.20133394","CA:12631@RTC12631.20133397","CA:12632@RTC12632.201333100","CA:12636@RTC12636.2017561231","CA:12679@RTC12679.201333109","CA:12681@RTC12681.201333112","CA:12801@RTC12801.201333115","CA:12951@RTC12951.202449932","CA:12977@RTC12977.202449933","CA:12983@RTC12983.201333124","CA:12984@RTC12984.201333127","CA:13203@RTC13203.19941010223.6","CA:13210@RTC13210.20118332","CA:13220@RTC13220.199311423","CA:13222@RTC13222.199311423","CA:12631.5@RTC12631.5.202143219","CA:12636.5@RTC12636.5.201333106","CA:12983.1@RTC12983.1.199572122"].contains k)
  let r ← applyInsuranceAdministration x
  return .onlyWhen true r r

theorem insuranceProceedingCalc_exact (k : String) (x : InsurerRequests) (r : CarrierProceedings) :
    resolve (insuranceProceedingCalcRule k) x = some r ↔ permits (insuranceProceedingCalcRule k) x r :=
  prescribed_effect _ _ _

inductive InsuranceProceedingQuestion where
  | carrierReturn12301 (facts : InsurerRequests)
  | carrierReturn12302 (facts : InsurerRequests)
  | carrierReturn12303 (facts : InsurerRequests)
  | carrierReturn12304 (facts : InsurerRequests)
  | carrierReturn12305 (facts : InsurerRequests)
  | carrierReturn12307 (facts : InsurerRequests)
  | carrierReturn12412 (facts : InsurerRequests)
  | carrierReturn12413 (facts : InsurerRequests)
  | carrierReturn12421 (facts : InsurerRequests)
  | carrierReturn12422 (facts : InsurerRequests)
  | carrierReturn12423 (facts : InsurerRequests)
  | carrierReturn12427 (facts : InsurerRequests)
  | carrierReturn12428 (facts : InsurerRequests)
  | carrierReturn12429 (facts : InsurerRequests)
  | carrierReturn12431 (facts : InsurerRequests)
  | carrierReturn12433 (facts : InsurerRequests)
  | carrierReturn12434 (facts : InsurerRequests)
  | carrierReturn12491 (facts : InsurerRequests)
  | carrierReturn12493 (facts : InsurerRequests)
  | carrierReturn12494 (facts : InsurerRequests)
  | carrierReturn12601 (facts : InsurerRequests)
  | carrierReturn12602 (facts : InsurerRequests)
  | carrierReturn12631 (facts : InsurerRequests)
  | carrierReturn12632 (facts : InsurerRequests)
  | carrierReturn12636 (facts : InsurerRequests)
  | carrierReturn12679 (facts : InsurerRequests)
  | carrierReturn12681 (facts : InsurerRequests)
  | carrierReturn12801 (facts : InsurerRequests)
  | carrierReturn12951 (facts : InsurerRequests)
  | carrierReturn12977 (facts : InsurerRequests)
  | carrierReturn12983 (facts : InsurerRequests)
  | carrierReturn12984 (facts : InsurerRequests)
  | carrierReturn13203 (facts : InsurerRequests)
  | carrierReturn13210 (facts : InsurerRequests)
  | carrierReturn13220 (facts : InsurerRequests)
  | carrierReturn13222 (facts : InsurerRequests)
  | carrierReturn12631_5 (facts : InsurerRequests)
  | carrierReturn12636_5 (facts : InsurerRequests)
  | carrierReturn12983_1 (facts : InsurerRequests)
  deriving Repr, ToJson, FromJson

def insuranceProceedingPlan : InsuranceProceedingQuestion → Plan TradeEffect
  | .carrierReturn12301 x => ⟨"CA:12301@RTC12301.20133331",carrierReturn12301Rows x⟩
  | .carrierReturn12302 x => ⟨"CA:12302@RTC12302.20133334",carrierReturn12302Rows x⟩
  | .carrierReturn12303 x => ⟨"CA:12303@RTC12303.20133337",carrierReturn12303Rows x⟩
  | .carrierReturn12304 x => ⟨"CA:12304@RTC12304.20133340",carrierReturn12304Rows x⟩
  | .carrierReturn12305 x => ⟨"CA:12305@RTC12305.20133343",carrierReturn12305Rows x⟩
  | .carrierReturn12307 x => ⟨"CA:12307@RTC12307.20133346",carrierReturn12307Rows x⟩
  | .carrierReturn12412 x => ⟨"CA:12412@RTC12412.20133349",carrierReturn12412Rows x⟩
  | .carrierReturn12413 x => ⟨"CA:12413@RTC12413.20133352",carrierReturn12413Rows x⟩
  | .carrierReturn12421 x => ⟨"CA:12421@RTC12421.20133355",carrierReturn12421Rows x⟩
  | .carrierReturn12422 x => ⟨"CA:12422@RTC12422.20133358",carrierReturn12422Rows x⟩
  | .carrierReturn12423 x => ⟨"CA:12423@RTC12423.20133361",carrierReturn12423Rows x⟩
  | .carrierReturn12427 x => ⟨"CA:12427@RTC12427.20133364",carrierReturn12427Rows x⟩
  | .carrierReturn12428 x => ⟨"CA:12428@RTC12428.20133367",carrierReturn12428Rows x⟩
  | .carrierReturn12429 x => ⟨"CA:12429@RTC12429.20133370",carrierReturn12429Rows x⟩
  | .carrierReturn12431 x => ⟨"CA:12431@RTC12431.20133373",carrierReturn12431Rows x⟩
  | .carrierReturn12433 x => ⟨"CA:12433@RTC12433.20133376",carrierReturn12433Rows x⟩
  | .carrierReturn12434 x => ⟨"CA:12434@RTC12434.20133379",carrierReturn12434Rows x⟩
  | .carrierReturn12491 x => ⟨"CA:12491@RTC12491.2017561230",carrierReturn12491Rows x⟩
  | .carrierReturn12493 x => ⟨"CA:12493@RTC12493.20133385",carrierReturn12493Rows x⟩
  | .carrierReturn12494 x => ⟨"CA:12494@RTC12494.20133388",carrierReturn12494Rows x⟩
  | .carrierReturn12601 x => ⟨"CA:12601@RTC12601.20133391",carrierReturn12601Rows x⟩
  | .carrierReturn12602 x => ⟨"CA:12602@RTC12602.20133394",carrierReturn12602Rows x⟩
  | .carrierReturn12631 x => ⟨"CA:12631@RTC12631.20133397",carrierReturn12631Rows x⟩
  | .carrierReturn12632 x => ⟨"CA:12632@RTC12632.201333100",carrierReturn12632Rows x⟩
  | .carrierReturn12636 x => ⟨"CA:12636@RTC12636.2017561231",carrierReturn12636Rows x⟩
  | .carrierReturn12679 x => ⟨"CA:12679@RTC12679.201333109",carrierReturn12679Rows x⟩
  | .carrierReturn12681 x => ⟨"CA:12681@RTC12681.201333112",carrierReturn12681Rows x⟩
  | .carrierReturn12801 x => ⟨"CA:12801@RTC12801.201333115",carrierReturn12801Rows x⟩
  | .carrierReturn12951 x => ⟨"CA:12951@RTC12951.202449932",carrierReturn12951Rows x⟩
  | .carrierReturn12977 x => ⟨"CA:12977@RTC12977.202449933",carrierReturn12977Rows x⟩
  | .carrierReturn12983 x => ⟨"CA:12983@RTC12983.201333124",carrierReturn12983Rows x⟩
  | .carrierReturn12984 x => ⟨"CA:12984@RTC12984.201333127",carrierReturn12984Rows x⟩
  | .carrierReturn13203 x => ⟨"CA:13203@RTC13203.19941010223.6",carrierReturn13203Rows x⟩
  | .carrierReturn13210 x => ⟨"CA:13210@RTC13210.20118332",carrierReturn13210Rows x⟩
  | .carrierReturn13220 x => ⟨"CA:13220@RTC13220.199311423",carrierReturn13220Rows x⟩
  | .carrierReturn13222 x => ⟨"CA:13222@RTC13222.199311423",carrierReturn13222Rows x⟩
  | .carrierReturn12631_5 x => ⟨"CA:12631.5@RTC12631.5.202143219",carrierReturn12631_5Rows x⟩
  | .carrierReturn12636_5 x => ⟨"CA:12636.5@RTC12636.5.201333106",carrierReturn12636_5Rows x⟩
  | .carrierReturn12983_1 x => ⟨"CA:12983.1@RTC12983.1.199572122",carrierReturn12983_1Rows x⟩

abbrev insuranceProceedingRule := readPlan insuranceProceedingPlan
theorem insuranceProceeding_cases (k : String) (x : InsuranceProceedingQuestion) (v : Judgments TradeEffect) :
    resolve (insuranceProceedingRule k) x = some v ↔ permits (insuranceProceedingRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
