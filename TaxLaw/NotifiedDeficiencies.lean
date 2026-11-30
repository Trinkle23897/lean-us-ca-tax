import TaxLaw.MarketEntries
import TaxLaw.FinalPetition
import TaxLaw.ProduceEvidence
import TaxLaw.MathCorrections
import TaxLaw.FiniteTaxReference

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

open California (Date)
open California.Statute (plusDays)
inductive AssessmentItem where
  | computed | stamp | stampCheck | excessCredit | restitution | estimated | quarterlyUI | child | allowance
  deriving Repr, DecidableEq, ToJson, FromJson

inductive CourtReason where
  | ordinary | consentPaid | termination | jeopardy | partnership | creditOverstated | carrybackExcess | foreignTax | fraud
  deriving Repr, DecidableEq, ToJson, FromJson

inductive ClericalReason where
  | none | arithmetic | tableUse | inconsistent | missing | excessAmount | excessPercent | tin32 | untaxedSE | tin21 | tin24 | identifier25A | recertification32 | wrongAge | noncustodial | recapture36 | expiredITIN | recertification24 | recertification25A | energyAudit | productID | vin30D | vin25E | vin45W | ssn151 | ssn108 | ssn224 | ssn225 | ssn6434
  deriving Repr, DecidableEq, ToJson, FromJson
structure AssessmentChange where
  item : AssessmentItem
  amount : Nat
  childUnpaid73 : Nat
  creditUsed : Nat
  correctCredit : Nat
  appealsClosed : Bool
  periodOpen : Bool
  deficiencyRestricted : Bool
  material : Bool
  evidence : TraderRights.Disputed
  deriving Repr, ToJson, FromJson

def initialAssessment (x : AssessmentChange) : Nat :=
  if !x.periodOpen || x.deficiencyRestricted then 0 else
  match x.item with
  | .estimated | .quarterlyUI => 0
  | .restitution => if x.appealsClosed then x.amount else 0
  | .excessCredit => min x.amount (x.creditUsed-x.correctCredit)
  | _ => x.amount
def parentAssessment (x : AssessmentChange) :=
  if x.item == .child then min (initialAssessment x) x.childUnpaid73 else 0
def erroneousWithholding : AssessmentChange :=
  ⟨.excessCredit,1000,0,990,130,true,true,false,true,TraderRights.discrepancies false true⟩

structure DeficiencyEvent where
  letter : Disputes.Letter
  asOf : Date
  taxSection : Nat := 1
  taxYear : Nat := 2025
  validOrdinaryNotice : Bool := false
  outsideUS : Bool := false
  fiduciaryNotified : Bool := false
  estateReturn : Bool := false
  joint : Bool := false
  separateNotified : Bool := false
  rescindedWithConsent : Bool := false
  waiverFiled : Bool := false
  samePeriod : Bool := false
  laterException : Bool := false
  reason : CourtReason := .ordinary
  claimed : Nat := 0
  courtAmount : Nat := 0
  additionalClaimByHearing : Bool := false
  smallCase7463 : Bool := false
  final7481 : Bool := false
  pendingAppeal7485 : Bool := false
  actionInBankruptcy : Bool := false
  correctionSuspendedDays : Nat := 0
  bankruptcySuspendedDays : Nat := 0
  duplicatedStayDays : Nat := 0
  clerical : ClericalReason := .none
  errorDefinitionAndReturnFace : Bool := false
  dischargeDate : Option Date := none
  incorrectTINData : Bool := false
  noticeExplainsError : Bool := false
  amendedFormSatisfied : Bool := false
  abatedAt : Option Date := none
  abatementRequested : Option Date := none
  caErrorNotice : Bool := false
  caLetter : Option Disputes.Letter := none
  deriving Repr,ToJson,FromJson
def suspendedFoundationSection (x : DeficiencyEvent) :=
  [4941,4942,4943,4944,4945,4951,4952,4955,4958,4971,4975].contains x.taxSection
def petitionSuspension (x : DeficiencyEvent) :=
  let correction := if suspendedFoundationSection x then x.correctionSuspendedDays else 0
  let insolvency := if x.bankruptcySuspendedDays > 0 then x.bankruptcySuspendedDays+60 else 0
  correction+insolvency - min (min correction insolvency) x.duplicatedStayDays
def newMathNotice (d : Date) : Bool := d.stamp > 20261125
def applicableMath (x : DeficiencyEvent) : Bool :=
  x.errorDefinitionAndReturnFace && match x.clerical with
  | .none => false
  | .ssn151 | .ssn224 | .ssn225 => 2025 ≤ x.taxYear && x.taxYear ≤ 2028
  | .ssn108 => x.dischargeDate.any (fun d => d.valid && d.stamp > 20251231)
  | .ssn6434 => x.taxYear ≥ 2026
  | _ => true
def statutoryCorrection (x : DeficiencyEvent) :=
  applicableMath x && x.noticeExplainsError &&
    (!newMathNotice x.letter.validDateMailed || x.amendedFormSatisfied)
def immediateAssessment (x : DeficiencyEvent) :=
  [CourtReason.creditOverstated,.carrybackExcess,.consentPaid,.termination,.jeopardy,.foreignTax].contains x.reason
def effectiveDeficiency (x : DeficiencyEvent) :=
  x.validOrdinaryNotice && x.clerical == .none && !x.rescindedWithConsent &&
    x.reason != .creditOverstated && x.reason != .carrybackExcess && x.reason != .partnership
def courtTiming (x : DeficiencyEvent) : Option Disputes.Timing := do
  guard (effectiveDeficiency x)
  let r := Disputes.outsideUS x.outsideUS
  let n := x.letter
  if petitionSuspension x == 0 then (Disputes.period r n).toOption else
    let d ← Returns.following (plusDays (Disputes.duration r + petitionSuspension x) n.validDateMailed) n.holidays
    let extended := Disputes.extend d n.deadlineSpecified
    return ⟨r,d,extended,n.legallyFiledAt.map (fun k => k.valid && k.stamp ≥ n.validDateMailed.stamp &&
      Disputes.inTime k d n.deadlineSpecified)⟩
def mathDecision (x : DeficiencyEvent) : Option Disputes.MathEffect := do
  guard (statutoryCorrection x && !immediateAssessment x)
  let n := x.letter
  let d := n.validDateMailed
  guard (d.valid && !x.abatementRequested.any (fun t => !t.valid || t.stamp < d.stamp))
  let due ← Returns.following (plusDays 60 d) n.holidays
  some (Disputes.mathEffect ⟨d,x.abatementRequested,x.caErrorNotice,n.holidays,true⟩ due)
def petitionFiled (x : DeficiencyEvent) :=
  (courtTiming x).any (fun d => d.timely == some true) &&
    x.letter.legallyFiledAt.any (fun d => x.asOf.stamp ≥ d.stamp)
def furtherDeficiencyBar (x : DeficiencyEvent) :=
  petitionFiled x && x.samePeriod && !x.laterException && x.reason != .fraud &&
    x.reason != .termination && x.reason != .jeopardy
def ordinaryDeficiencyHeld (x : DeficiencyEvent) :=
  if x.waiverFiled || immediateAssessment x then false
  else if let some v := mathDecision x then
    v.mustAbateAndReassessOnlyUnderDeficiencyProcess && x.abatementRequested.any (fun d => d.stamp ≤ x.asOf.stamp)
  else if let some v := courtTiming x then
    Disputes.preventsOrdinary (x.asOf.stamp ≤ v.bySpecifiedOrLaw.stamp)
      (petitionFiled x) (!x.final7481)
  else true
def levyStopped6213 (x : DeficiencyEvent) :=
  ordinaryDeficiencyHeld x ||
    (mathDecision x).any (fun v => x.asOf.stamp ≤ v.federalLastRequestAndLevyStay.stamp)
def greaterDeficiency (x : DeficiencyEvent) :=
  petitionFiled x && !x.smallCase7463 && x.additionalClaimByHearing
def finalDeficiency (x : DeficiencyEvent) : Option Nat :=
  if petitionFiled x && x.final7481 && (x.courtAmount ≤ x.claimed || greaterDeficiency x) then
    some x.courtAmount else none
def incomeCourtFile : DeficiencyEvent :=
  {letter := ⟨⟨2025,1,14⟩,none,some ⟨2025,4,14⟩,[]⟩, asOf := ⟨2025,4,16⟩,
   validOrdinaryNotice := true,claimed := 1000,courtAmount := 900,samePeriod := true,final7481 := true}
inductive DeficiencyResult where
  | assessed (amount parent : Nat) (corroborate : Bool)
  | ref (source : String)
  | review (us ca : Option Disputes.Timing) (mailings : Nat)
      (correction : Option Disputes.MathEffect) (abatementNotice : Bool)
      (furtherNoticeBar assessmentHeld collectionHeld largerAllowed : Bool)
      (finalAmount disallowed : Option Nat)
  deriving Repr,DecidableEq,ToJson
def redeterminationCase (x : DeficiencyEvent) : DeficiencyResult :=
  let f := finalDeficiency x
  .review (courtTiming x) (x.caLetter.bind fun l => (Disputes.period .caNPA l).toOption)
    (Disputes.mailings x.joint x.separateNotified) (mathDecision x)
    ((mathDecision x).isSome && x.abatedAt.any newMathNotice) (furtherDeficiencyBar x) (ordinaryDeficiencyHeld x)
    (levyStopped6213 x) (greaterDeficiency x) f (f.map (x.claimed-·))
def initialNoticeValue (x : AssessmentChange) : DeficiencyResult :=
  .assessed (initialAssessment x) (parentAssessment x) (TraderRights.corroborate x.evidence)

def supplementMaterialValue (x : AssessmentChange) : DeficiencyResult :=
  .assessed (if x.material then initialAssessment x else 0)
    (if x.material then parentAssessment x else 0) (TraderRights.corroborate x.evidence)

def assessmentAuthoritiesValue (x : Fin 6) : DeficiencyResult :=
  .ref (["7421","7507","6342","5703","5006(c)","chapter 66"][x.val]?.getD "")

def mailDeficiencyValue (x : DeficiencyEvent) : DeficiencyResult :=
  redeterminationCase x

def petitionLimitsValue (x : DeficiencyEvent) : DeficiencyResult :=
  redeterminationCase x

def redetermineMoreValue (x : DeficiencyEvent) : DeficiencyResult :=
  redeterminationCase x

def finalCourtAmountValue (x : DeficiencyEvent) : DeficiencyResult :=
  redeterminationCase x

def proceduralCrossReferencesValue (x : Fin 4) : DeficiencyResult :=
  .ref (["subchapter B of chapter 70","subchapter A of chapter 70","chapter 71","subchapter C"][x.val]?.getD "")

theorem math_notice_effective_day :
    !newMathNotice ⟨2026,11,25⟩ ∧ newMathNotice ⟨2026,11,26⟩ := by decide +kernel
theorem restricted_excess_credit :
    initialAssessment erroneousWithholding = 860 ∧
    initialAssessment {erroneousWithholding with item := .quarterlyUI} = 0 := by decide +kernel
theorem deficiency_reduced_by_court :
    furtherDeficiencyBar incomeCourtFile ∧ finalDeficiency incomeCourtFile = some 900 ∧
    finalDeficiency {incomeCourtFile with rescindedWithConsent := true} = none := by decide +kernel
def initialNoticeRows (x : AssessmentChange) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let n := initialAssessment x

  [[val true n],
   [val (x.item == .computed) n],
   [val (x.item == .stamp) n],
   [val (x.item == .stampCheck) n],
   [val (x.item == .excessCredit) n],
   [val (x.item == .restitution) n],
   [ok (x.item == .restitution && !x.appealsClosed)],
   [traceIf (x.item == .restitution && x.appealsClosed) "Underlying liability challenge restricted"],
   [val (x.item == .estimated) n],
   [val (x.item == .quarterlyUI) n],
   [val (x.item == .child) (parentAssessment x)],
   [traceIf (x.evidence.forumUSCourt && TraderRights.corroborate x.evidence) "Produce other probative information"],
   [checkIf x.deficiencyRestricted "Deficiency proceedings"]]

def supplementMaterialRows (x : AssessmentChange) : TradeRows :=
  let val (b : Bool) (n : Nat) := valueIf b n

  [[val (x.material && x.periodOpen) (initialAssessment x)],
   [checkIf x.deficiencyRestricted "6213"]]

def assessmentAuthoritiesRows (x : Fin 6) : TradeRows :=


  [[checkIf (x.val == 0) "7421"],
   [checkIf (x.val == 1) "7507"],
   [checkIf (x.val == 2) "6342"],
   [checkIf (x.val == 3) "5703"],
   [checkIf (x.val == 4) "5006(c)"],
   [checkIf (x.val == 5) "chapter 66"]]

def mailDeficiencyRows (x : DeficiencyEvent) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let a := effectiveDeficiency x

  List.flatten
    [[[ok a],
      [ok (a && !x.fiduciaryNotified && !x.estateReturn)],
      [countIf (a && x.joint) (Disputes.mailings true x.separateNotified)],
      [ok (a && !x.fiduciaryNotified && x.estateReturn)],
      [traceIf (furtherDeficiencyBar x) "No additional notice"]],
     List.replicate 5 [checkIf x.laterException "Authority for separate adjustment"],
     [[traceIf x.rescindedWithConsent "Rescinded notice"]]]

def petitionLimitsRows (x : DeficiencyEvent) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let t := courtTiming x
  let p := petitionFiled x
  let e := mathDecision x
  let err (r : ClericalReason) := ok (applicableMath x && x.clerical == r)

  List.flatten
    [[[day (t.map (·.bySpecifiedOrLaw)), ok (ordinaryDeficiencyHeld x)],
      [traceIf e.isSome "Correction notice only", checkIf (applicableMath x && !statutoryCorrection x) "Error explanation and applicable notice requirements"],
      [day (e.map (·.federalLastRequestAndLevyStay))],
      [ok (e.isSome && levyStopped6213 x)],
      [ok (x.reason == .carrybackExcess)],
      [ok (x.reason == .consentPaid)]],
     List.replicate 3 [ok (x.reason == .creditOverstated)],
     [[val (t.isSome && !p && !ordinaryDeficiencyHeld x) x.claimed],
      [ok x.waiverFiled],
      [countIf (suspendedFoundationSection x) x.correctionSuspendedDays],
      [countIf (x.bankruptcySuspendedDays > 0) (60+x.bankruptcySuspendedDays)],
      [ok x.actionInBankruptcy]],
     List.replicate 3 [ok (applicableMath x)],
     [[err .arithmetic],
      [err .tableUse],
      [err .inconsistent],
      [err .missing],
      [ok (applicableMath x && (x.clerical == .excessAmount || x.clerical == .excessPercent))],
      [err .excessAmount],
      [err .excessPercent],
      [ok (applicableMath x && (x.clerical == .excessAmount || x.clerical == .excessPercent))],
      [err .tin32],
      [err .untaxedSE],
      [err .tin21],
      [err .tin24],
      [err .identifier25A],
      [err .recertification32]],
     List.replicate 3 [err .wrongAge],
     [[err .noncustodial],
      [err .recapture36],
      [err .expiredITIN],
      [err .recertification24],
      [err .recertification25A],
      [err .energyAudit],
      [err .productID],
      [err .vin30D],
      [err .vin25E],
      [err .vin45W],
      [err .ssn151],
      [err .ssn108],
      [err .ssn224],
      [err .ssn225],
      [err .ssn6434],
      [ok (applicableMath x && x.incorrectTINData)],
      [checkIf (x.reason == .creditOverstated) "6201"],
      [checkIf (x.reason == .termination || x.reason == .jeopardy) "Special assessment"],
      [ok (x.reason == .foreignTax)],
      [ok (x.reason == .foreignTax)],
      [checkIf (x.reason == .partnership) "Special adjustment"]]]

def redetermineMoreRows (x : DeficiencyEvent) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let p := petitionFiled x

  [[val (greaterDeficiency x) x.courtAmount],
   [traceIf (p && x.taxSection < 4900) "Related periods; consider equitable recoupment"],
   [traceIf (p && (x.taxSection == 507 || x.taxSection ≥ 4900)) "Facts of other acts and periods"],
   [ok (p && x.final7481)],
   [checkIf p "6512(b)"]]

def finalCourtAmountRows (x : DeficiencyEvent) : TradeRows :=
  let val (b : Bool) (n : Nat) := valueIf b n
  let p := petitionFiled x
  let f := finalDeficiency x

  List.flatten
    [[[val f.isSome (f.getD 0), val f.isSome (x.claimed-f.getD 0)],
      [checkIf x.pendingAppeal7485 "7485"]],
     List.replicate 4 [checkIf p "Tax Court proceedings"],
     [[checkIf f.isSome "6161"]]]

def proceduralCrossReferencesRows (x : Fin 4) : TradeRows :=


  [[checkIf (x.val == 0) "subchapter B of chapter 70"],
   [checkIf (x.val == 1) "subchapter A of chapter 70"],
   [checkIf (x.val == 2) "chapter 71"],
   [checkIf (x.val == 3) "subchapter C"]]

inductive NoticeAndCourtQuestion where
  | initialNotice (facts : AssessmentChange)
  | supplementMaterial (facts : AssessmentChange)
  | assessmentAuthorities (facts : Fin 6)
  | mailDeficiency (facts : DeficiencyEvent)
  | petitionLimits (facts : DeficiencyEvent)
  | redetermineMore (facts : DeficiencyEvent)
  | finalCourtAmount (facts : DeficiencyEvent)
  | proceduralCrossReferences (facts : Fin 4)
  deriving Repr, ToJson, FromJson

def noticeAndCourtPlan : NoticeAndCourtQuestion → Plan TradeEffect
  | .initialNotice x => ⟨"US:6201",initialNoticeRows x⟩
  | .supplementMaterial x => ⟨"US:6204",supplementMaterialRows x⟩
  | .assessmentAuthorities x => ⟨"US:6207",assessmentAuthoritiesRows x⟩
  | .mailDeficiency x => ⟨"US:6212",mailDeficiencyRows x⟩
  | .petitionLimits x => ⟨"US:6213",petitionLimitsRows x⟩
  | .redetermineMore x => ⟨"US:6214",redetermineMoreRows x⟩
  | .finalCourtAmount x => ⟨"US:6215",finalCourtAmountRows x⟩
  | .proceduralCrossReferences x => ⟨"US:6216",proceduralCrossReferencesRows x⟩

abbrev noticeAndCourtRule := readPlan noticeAndCourtPlan
theorem noticeAndCourt_cases (k : String) (x : NoticeAndCourtQuestion) (v : Judgments TradeEffect) :
    resolve (noticeAndCourtRule k) x = some v ↔ permits (noticeAndCourtRule k) x v :=
  prescribed_effect _ _ _

def noticeAndCourtAnswer (x : NoticeAndCourtQuestion) :=
  some (match x with
    | .initialNotice q => initialNoticeValue q
    | .supplementMaterial q => supplementMaterialValue q
    | .assessmentAuthorities q => assessmentAuthoritiesValue q
    | .mailDeficiency q => mailDeficiencyValue q
    | .petitionLimits q => petitionLimitsValue q
    | .redetermineMore q => redetermineMoreValue q
    | .finalCourtAmount q => finalCourtAmountValue q
    | .proceduralCrossReferences q => proceduralCrossReferencesValue q)

def noticeAndCourtCalcRule (k : String) (x : NoticeAndCourtQuestion) : Option (Resolution DeficiencyResult) := do
  let ok : Bool := match x with
    | .initialNotice _ => k == "US:6201"
    | .supplementMaterial _ => k == "US:6204"
    | .assessmentAuthorities _ => k == "US:6207"
    | .mailDeficiency _ => k == "US:6212"
    | .petitionLimits _ => k == "US:6213"
    | .redetermineMore _ => k == "US:6214"
    | .finalCourtAmount _ => k == "US:6215"
    | .proceduralCrossReferences _ => k == "US:6216"
  guard ok
  let r ← noticeAndCourtAnswer x
  return .onlyWhen true r r

theorem noticeAndCourtCalc_exact (k : String) (x : NoticeAndCourtQuestion) (r : DeficiencyResult) :
    resolve (noticeAndCourtCalcRule k) x = some r ↔ permits (noticeAndCourtCalcRule k) x r :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
