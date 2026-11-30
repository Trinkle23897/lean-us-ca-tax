import TaxLaw.MarketEntries
import TaxLaw.TaxAdministration
import TaxLaw.TaxDelivery
import TaxLaw.PractitionerAdvice

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

inductive NoticeCategory where
  | due | deficiency | matching | proposedAppeals | other
  deriving Repr, DecidableEq, ToJson, FromJson

inductive AgentOfTaxpayer where
  | direct | affiliate | shareholder
  deriving Repr, DecidableEq, ToJson, FromJson

deriving instance Repr, ToJson, FromJson for TraderRights.Mark
deriving instance Repr, ToJson, FromJson for TraderRights.Delivery
deriving instance Repr, ToJson, FromJson for Examination.Interview
structure TaxDeposit where
  required : Bool
  failureSubtitleCOr33 : Bool
  handNoticeActive : Bool
  cancelledHere : Bool
  collected : California.Date
  bankClosures : List California.Date
  collectible : Nat
  actualCents : Nat
  separateCents : Nat
  deriving Repr, ToJson, FromJson

structure PostFacts where
  item : TraderRights.Delivery
  payment : Bool
  certifiedExtended : Bool
  privatePrimaFacie : Bool
  publicTimelyReliableRegularRecordsCriteria : Bool
  deriving Repr, ToJson, FromJson

structure ResaleFacts where
  revenueAsset : Bool
  personal : Bool
  stillHeld : Bool
  gross : Nat
  expenses : Nat
  publicNoticeDays : Nat
  debt : Nat
  chargedMonths : Nat
  paid : Nat
  acquired : California.Date
  paidOn : California.Date
  deriving Repr, ToJson, FromJson

structure FailedInstitution where
  coveredBusiness : Bool
  insolvencyStop : Bool
  substitutedClaims : Bool
  taxImpairsDepositors : Bool
  ch21or23 : Bool
  depositorsPaid : Bool
  tax : Nat
  paid : Nat
  assetsLeft : Nat
  closureDays : Nat
  deriving Repr, ToJson, FromJson

structure FilmCopy where
  authorizedCopy : Bool
  safeguarded : Bool
  unauthorizedUse : Bool
  deriving Repr, ToJson, FromJson

structure ValueDemand where
  determination : California.Date
  request : California.Date
  chapter : Nat
  requestedValue : Nat
  properWrittenRequest : Bool
  computation : Bool
  appraisal : Bool
  deriving Repr, ToJson, FromJson

structure InterviewFacts where
  facts : Examination.Interview
  determination : Bool
  collection : Bool
  supervisorApprovedHindranceContact : Bool
  deriving Repr, ToJson, FromJson

structure DeficiencyLetter where
  kind : NoticeCategory
  tax : Nat
  interest : Nat
  additions : Nat
  penalties : Nat
  basisStated : Bool
  sumsIdentified : Bool
  deriving Repr, ToJson, FromJson

structure AdvicePrivilege where
  advice : TraderRights.Communication
  recipient : AgentOfTaxpayer
  deriving Repr, ToJson, FromJson

def separateDeposit (x : TaxDeposit) :=
  x.required && x.failureSubtitleCOr33 && x.handNoticeActive && !x.cancelledHere
def secondBankDay (x : TaxDeposit) : Option California.Date := do
  guard (separateDeposit x && x.collected.valid && x.actualCents > 0)
  let first ← Returns.following (California.Statute.plusDays 1 x.collected) x.bankClosures
  Returns.following (California.Statute.plusDays 1 first) x.bankClosures
def privateDelivery (x : PostFacts) :=
  match x.item.mark with | .serviceDesignatedRegularDatabaseOrCover _ => true | _ => false
def registeredPost (x : PostFacts) :=
  match x.item.mark with | .registered _ => true | _ => false
def privateMark (x : PostFacts) :=
  match x.item.mark with | .authorizedOtherPostmark _ => true | _ => false
def proofDelivery (x : PostFacts) :=
  let q := x.item
  q.codeItem && q.depositedPrepaidProperlyAddressedInUS && !q.barredNonTaxCourtOrOtherMethodMandated &&
  !q.mediumOfPaymentNotActuallyReceivedAndAccounted &&
    (registeredPost x || x.certifiedExtended ||
      (privateDelivery x && x.publicTimelyReliableRegularRecordsCriteria && x.privatePrimaFacie))
def effectivePost (x : PostFacts) : Option Nat :=
  if privateDelivery x && !x.publicTimelyReliableRegularRecordsCriteria then none else
    TraderRights.mailDay {x.item with
      lateDeliveredProperOfficeOrBank := x.item.lateDeliveredProperOfficeOrBank || proofDelivery x}
def debtPlusInterest (x : ResaleFacts) := x.debt*(100+x.chargedMonths)
def reconvey7506 (x : ResaleFacts) :=
  x.revenueAsset && !x.personal && x.stillHeld &&
    Procedure.withinMonths x.acquired 24 x.paidOn && x.paid*100 ≥ debtPlusInterest x
def suspended7507 (x : FailedInstitution) :=
  x.coveredBusiness && (x.insolvencyStop || x.substitutedClaims) && !x.ch21or23 &&
    x.taxImpairsDepositors && !x.depositorsPaid
def allowed7507 (x : FailedInstitution) :=
  if suspended7507 x then 0
  else if x.coveredBusiness && !x.ch21or23 && x.substitutedClaims && x.depositorsPaid
    then min x.tax x.assetsLeft else x.tax
def valueReply (x : ValueDemand) :=
  if x.properWrittenRequest && [11,12,13].contains x.chapter then
    some (California.Statute.plusDays 45 (Remedy.laterDate x.determination x.request))
  else none
def officialInterview (x : InterviewFacts) :=
  x.facts.relatesToDeterminationOrCollection && !x.facts.criminalOrOfficerIntegrityInquiry
inductive AdministrativeDuty where
  | trust (cents collectSeparate shortCents : Nat) (byDay : Option California.Date)
  | mailing (deemed : Option Nat) (evidence : Bool)
  | resale (authorized mayLease mayReturn : Bool) (gross charges requiredCents : Nat)
  | bank (exemptFromCollection : Bool) (assessable erroneous daysPaused : Nat)
  | film (permitted potentialBreach : Bool)
  | explanation (deadline : Option California.Date)
  | remainder (values : Option Examination.Remainder)
  | interview (suspend recordTaxpayer recordIRS copy explain representation unaccompanied notifyDirectly : Bool)
  | notice (detailsRequired incomplete : Bool) (sum : Nat)
  | privileged (federal californiaIncome californiaSales : Bool)
  deriving Repr, DecidableEq, ToJson
def trustResponse (x : TaxDeposit) : AdministrativeDuty :=
  let separate := separateDeposit x
  .trust (if x.required then x.actualCents else 0) (if separate then x.collectible else 0)
    (if separate then x.actualCents-x.separateCents else 0) (secondBankDay x)
def fridayCollection : TaxDeposit :=
  ⟨true,true,true,false,⟨2025,9,5⟩,[⟨2025,9,8⟩],100000,80000,60000⟩
def properPost : PostFacts :=
  ⟨⟨true,true,false,false,1,100,98,.registered 98,false,true,1999999,true⟩,true,false,false,false⟩
def saleBack : ResaleFacts :=
  ⟨true,false,true,5000,100,20,5000,18,5900,⟨2023,11,1⟩,⟨2025,5,1⟩⟩
def consultation : InterviewFacts :=
  ⟨⟨true,false,true,false,true,true,true,true,true⟩,false,true,false⟩
def attorneyAnalog : AdvicePrivilege :=
  ⟨⟨.irs,true,true,true,true,false,false,false,false,⟨2025,4,1⟩⟩,.direct⟩

def trustMoneyValue (x : TaxDeposit) : AdministrativeDuty :=
  trustResponse x

def deemedDeliveryValue (x : PostFacts) : AdministrativeDuty :=
  .mailing (effectivePost x) (proofDelivery x)

def personalPropertyResaleValue (x : ResaleFacts) : AdministrativeDuty :=
  let yes := x.revenueAsset && x.personal
  .resale (yes && x.stillHeld) false false (if yes && !x.stillHeld then x.gross else 0) x.expenses 0

def governmentLandValue (x : ResaleFacts) : AdministrativeDuty :=
  let real := x.revenueAsset && !x.personal && x.stillHeld
  .resale (real && x.publicNoticeDays ≥ 20) real (reconvey7506 x) x.gross x.expenses (debtPlusInterest x)

def bankAbatementValue (x : FailedInstitution) : AdministrativeDuty :=
  .bank (suspended7507 x) (allowed7507 x) (if suspended7507 x then x.paid else 0)
    (if !x.ch21or23 && x.closureDays > 0 then x.closureDays+90 else 0)

def separateTrustDepositValue (x : TaxDeposit) : AdministrativeDuty :=
  trustResponse x

def filmReproductionValue (x : FilmCopy) : AdministrativeDuty :=
  .film (x.authorizedCopy && x.safeguarded) x.unauthorizedUse

def appraisalReplyValue (x : ValueDemand) : AdministrativeDuty :=
  .explanation (valueReply x)

def remainderFactorValue (x : Examination.EstateRemainder) : AdministrativeDuty :=
  .remainder (Examination.remainder x).toOption

def interviewGuaranteesValue (x : InterviewFacts) : AdministrativeDuty :=
  let q := x.facts
  let (pause,tape,irs,copy,alone) := Examination.interview q
  let a := officialInterview x
  .interview (a && pause) (a && tape) (a && irs) (a && copy) (a && q.inPerson)
    (a && q.inPerson && q.admittedRepresentativeWrittenPowerAndEligible) (a && alone)
    (a && x.supervisorApprovedHindranceContact)

def noticeDetailsValue (x : DeficiencyLetter) : AdministrativeDuty :=
  let a := x.kind != .other
  .notice a (a && (!x.basisStated || !x.sumsIdentified)) (x.tax+x.interest+x.additions+x.penalties)

def advisorCommunicationsValue (x : AdvicePrivilege) : AdministrativeDuty :=
  .privileged (TraderRights.federal x.advice) (TraderRights.state true x.advice)
    (TraderRights.state false x.advice)


theorem mailed_deposit_threshold :
    effectivePost properPost = some 98 ∧
    effectivePost {properPost with item := {properPost.item with amountCents := 2000000}} = none :=
  by decide +kernel
theorem deposit_second_banking_day :
    secondBankDay fridayCollection = some ⟨2025,9,10⟩ := by decide +kernel

def trustMoneyRows (x : TaxDeposit) : TradeRows :=
  let pay (b : Bool) (n : Nat) := ratioIf b n 100

  [[pay x.required x.actualCents],
   [checkIf x.required "§§6672, 7202"]]

def deemedDeliveryRows (x : PostFacts) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)
  let q := x.item

  List.flatten
    [[[num (effectivePost x)],
      [ok q.codeItem],
      [num (TraderRights.cancelDay q.mark)],
      [countIf (!x.payment) q.dueIncludingExtension],
      [countIf x.payment q.dueIncludingExtension],
      [ok q.depositedPrepaidProperlyAddressedInUS],
      [ok (privateMark x)],
      [ok (registeredPost x)],
      [ok (proofDelivery x)],
      [num ((TraderRights.cancelDay q.mark).filter (fun _ => registeredPost x))],
      [ok x.certifiedExtended],
      [ok q.barredNonTaxCourtOrOtherMethodMandated],
      [ok q.barredNonTaxCourtOrOtherMethodMandated],
      [ok q.mediumOfPaymentNotActuallyReceivedAndAccounted],
      [ok q.barredNonTaxCourtOrOtherMethodMandated],
      [num ((effectivePost x).filter (fun _ => q.deposit6302c))]],
     List.replicate 3 [ok (q.deposit6302c && q.mailed+2 ≤ q.dueIncludingExtension && q.depositedPrepaidProperlyAddressedInUS)],
     [[ok (q.deposit6302c && registeredPost x)],
      [ok (q.deposit6302c && q.anyTaxDepositedMoreThanMonthlyRequired && q.amountCents ≥ 2000000)],
      [ok (privateDelivery x)],
      [ok (privateDelivery x)]],
     List.replicate 4 [ok (privateDelivery x && x.publicTimelyReliableRegularRecordsCriteria)],
     [[ok (privateDelivery x && x.privatePrimaFacie)]]]

def personalPropertyResaleRows (x : ResaleFacts) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n

  [[ok (x.revenueAsset && x.personal)],
   [val (x.revenueAsset && x.personal && !x.stillHeld) x.gross, val true x.expenses]]

def governmentLandRows (x : ResaleFacts) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let land := x.revenueAsset && !x.personal && x.stillHeld

  [[ok land],
   [ok (land && x.publicNoticeDays ≥ 20)],
   [ok land],
   [pay (reconvey7506 x) (debtPlusInterest x)]]

def bankAbatementRows (x : FailedInstitution) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n

  [[ok (x.insolvencyStop && suspended7507 x)],
   [ok (x.substitutedClaims && suspended7507 x)],
   [val (suspended7507 x) x.paid],
   [val (x.insolvencyStop && !suspended7507 x) (allowed7507 x)],
   [val (x.substitutedClaims && x.depositorsPaid) (allowed7507 x)],
   [countIf (x.closureDays > 0 && !x.ch21or23) (x.closureDays+90)],
   [ok x.ch21or23]]

def separateTrustDepositRows (x : TaxDeposit) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)

  [[ok x.required],
   [ok x.failureSubtitleCOr33],
   [ok x.handNoticeActive],
   [ok (separateDeposit x)],
   [day (secondBankDay x), pay (separateDeposit x) x.actualCents],
   [ok x.cancelledHere]]

def filmReproductionRows (x : FilmCopy) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok x.authorizedCopy],
   [ok x.safeguarded],
   [checkIf x.unauthorizedUse "§7213"]]

def appraisalReplyRows (x : ValueDemand) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let needed := (valueReply x).isSome

  [[day (valueReply x)],
   [val needed x.requestedValue],
   [traceIf needed "Describe basis"],
   [ok (needed && x.computation)],
   [ok (needed && x.appraisal)],
   [traceIf needed "Value and method generally nonbinding"]]

def remainderFactorRows (x : Examination.EstateRemainder) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)
  let result := (Examination.remainder x).toOption

  [[pay result.isSome ((result.map (·.remainderCents)).getD 0)],
   [num (result.map (·.factorMillionths))],
   [num (result.map (·.section7520BP))],
   [countIf (Examination.admissible x) x.priorMonthsElected],
   [ok x.ordinaryUnrestrictedTermCertainNoExceptionsEligibilityAndFactsConfirmed],
   [num (result.map (·.midterm120BP))],
   [countIf true 10],
   [dateIf true x.valuation],
   [num (result.map (·.factorMillionths))]]

def interviewGuaranteesRows (x : InterviewFacts) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let q := x.facts
  let a := officialInterview x

  [[ok (a && q.inPerson && q.advanceTaxpayerRequestWithOwnCostAndEquipment)],
   [ok (a && q.inPerson && q.agencyGaveRecordingNoticeInAdvance)],
   [ok (a && q.inPerson && q.agencyGaveRecordingNoticeInAdvance)],
   [ok (a && q.copyRequestedWithReimbursement && q.agencyGaveRecordingNoticeInAdvance)],
   [ok (a && q.inPerson)],
   [traceIf (a && q.inPerson && x.determination) "Explain audit process and rights"],
   [traceIf (a && q.inPerson && x.collection) "Explain collection and rights"],
   [ok (a && !q.issuedByAdministrativeSummons && q.clearRequestForPermittedConsultation)],
   [ok (a && q.admittedRepresentativeWrittenPowerAndEligible), ok (a && x.supervisorApprovedHindranceContact)],
   [ok q.criminalOrOfficerIntegrityInquiry]]

def noticeDetailsRows (x : DeficiencyLetter) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"

  [[traceIf (x.kind != .other) "State basis and itemized amounts. Insufficiency alone does not invalidate."],
   [ok (x.kind != .other)],
   [ok (x.kind == .due || x.kind == .deficiency)],
   [ok (x.kind == .matching)],
   [ok (x.kind == .proposedAppeals)]]

def advisorCommunicationsRows (x : AdvicePrivilege) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let q := x.advice
  let blocked := q.writtenPromotionWithinFederalShelterExclusion

  [[ok (TraderRights.federal q)],
   [ok q.noncriminalTax],
   [ok (q.noncriminalTax && q.forum == .irs)],
   [ok (q.noncriminalTax && q.forum == .federalByOrAgainstUS)],
   [ok (TraderRights.common q)],
   [ok q.practitionerUnder31USC330],
   [ok q.withinFederalTaxScope],
   [ok blocked],
   [ok blocked],
   [ok (blocked && x.recipient == .direct)],
   [ok (blocked && x.recipient == .affiliate)],
   [ok (blocked && x.recipient == .shareholder)],
   [ok blocked]]

inductive RevenueProcessingQuestion where
  | trustMoney (facts : TaxDeposit)
  | deemedDelivery (facts : PostFacts)
  | personalPropertyResale (facts : ResaleFacts)
  | governmentLand (facts : ResaleFacts)
  | bankAbatement (facts : FailedInstitution)
  | separateTrustDeposit (facts : TaxDeposit)
  | filmReproduction (facts : FilmCopy)
  | appraisalReply (facts : ValueDemand)
  | remainderFactor (facts : Examination.EstateRemainder)
  | interviewGuarantees (facts : InterviewFacts)
  | noticeDetails (facts : DeficiencyLetter)
  | advisorCommunications (facts : AdvicePrivilege)
  deriving Repr, ToJson, FromJson

def revenueProcessingPlan : RevenueProcessingQuestion → Plan TradeEffect
  | .trustMoney x => ⟨"US:7501",trustMoneyRows x⟩
  | .deemedDelivery x => ⟨"US:7502",deemedDeliveryRows x⟩
  | .personalPropertyResale x => ⟨"US:7505",personalPropertyResaleRows x⟩
  | .governmentLand x => ⟨"US:7506",governmentLandRows x⟩
  | .bankAbatement x => ⟨"US:7507",bankAbatementRows x⟩
  | .separateTrustDeposit x => ⟨"US:7512",separateTrustDepositRows x⟩
  | .filmReproduction x => ⟨"US:7513",filmReproductionRows x⟩
  | .appraisalReply x => ⟨"US:7517",appraisalReplyRows x⟩
  | .remainderFactor x => ⟨"US:7520",remainderFactorRows x⟩
  | .interviewGuarantees x => ⟨"US:7521",interviewGuaranteesRows x⟩
  | .noticeDetails x => ⟨"US:7522",noticeDetailsRows x⟩
  | .advisorCommunications x => ⟨"US:7525",advisorCommunicationsRows x⟩

abbrev revenueProcessingRule := readPlan revenueProcessingPlan
theorem revenueProcessing_cases (k : String) (x : RevenueProcessingQuestion) (v : Judgments TradeEffect) :
    resolve (revenueProcessingRule k) x = some v ↔ permits (revenueProcessingRule k) x v :=
  prescribed_effect _ _ _

def revenueProcessingAnswer (x : RevenueProcessingQuestion) :=
  some (match x with
    | .trustMoney q => trustMoneyValue q
    | .deemedDelivery q => deemedDeliveryValue q
    | .personalPropertyResale q => personalPropertyResaleValue q
    | .governmentLand q => governmentLandValue q
    | .bankAbatement q => bankAbatementValue q
    | .separateTrustDeposit q => separateTrustDepositValue q
    | .filmReproduction q => filmReproductionValue q
    | .appraisalReply q => appraisalReplyValue q
    | .remainderFactor q => remainderFactorValue q
    | .interviewGuarantees q => interviewGuaranteesValue q
    | .noticeDetails q => noticeDetailsValue q
    | .advisorCommunications q => advisorCommunicationsValue q)

def revenueProcessingCalcRule (k : String) (x : RevenueProcessingQuestion) : Option (Resolution AdministrativeDuty) := do
  let ok : Bool := match x with
    | .trustMoney _ => k == "US:7501"
    | .deemedDelivery _ => k == "US:7502"
    | .personalPropertyResale _ => k == "US:7505"
    | .governmentLand _ => k == "US:7506"
    | .bankAbatement _ => k == "US:7507"
    | .separateTrustDeposit _ => k == "US:7512"
    | .filmReproduction _ => k == "US:7513"
    | .appraisalReply _ => k == "US:7517"
    | .remainderFactor _ => k == "US:7520"
    | .interviewGuarantees _ => k == "US:7521"
    | .noticeDetails _ => k == "US:7522"
    | .advisorCommunications _ => k == "US:7525"
  guard ok
  let r ← revenueProcessingAnswer x
  return .onlyWhen true r r

theorem revenueProcessingCalc_exact (k : String) (x : RevenueProcessingQuestion) (r : AdministrativeDuty) :
    resolve (revenueProcessingCalcRule k) x = some r ↔ permits (revenueProcessingCalcRule k) x r :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
