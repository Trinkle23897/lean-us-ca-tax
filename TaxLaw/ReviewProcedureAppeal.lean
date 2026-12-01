import TaxLaw.ReviewProcedureCommon
import TaxLaw.ContestedDeficiency

namespace TaxLaw.ReviewProcedure
open Lean StateProcedureLaw
open California (Date)
open California.Statute (plusDays)

inductive NoticeAddress where
  | california | otherUS | foreign
  deriving Repr, ToJson, FromJson

def mailAllowance : NoticeAddress → Nat
  | .california => 5
  | .otherUS => 10
  | .foreign => 20

structure ActionLetter where
  mailed : Date
  destination : NoticeAddress
  printedLastDay : Option Date
  holidays : List Date
  writtenAppealFiled : Option Date
  deriving Repr, ToJson, FromJson

-- Ordinary mailed NOA, with the OTA rules effective June 30, 2023.
-- Apply §30204 to the period measured from mailing. Preserve the
-- independent §19045(b)(2) guarantee through any later printed date.
def actionDue (x : ActionLetter) : Option Date := do
  guard (x.mailed.valid && x.mailed.stamp ≥ 20230630 && x.printedLastDay.all Date.valid)
  let statutory := plusDays (30 + mailAllowance x.destination) x.mailed
  let stated := x.printedLastDay.getD statutory
  withClosures (if stated.stamp > statutory.stamp then stated else statutory) (some x.holidays)

def actionAppealTimely (x : ActionLetter) : Option Bool := do
  let due ← actionDue x
  let filed ← x.writtenAppealFiled
  guard (filed.valid && filed.stamp ≥ x.mailed.stamp)
  return filed.stamp ≤ due.stamp

def actionEvidence (x : ActionLetter) : Findings :=
  let required := x.mailed.valid && x.mailed.year ≥ 2000
  let shown := x.printedLastDay.any Date.valid
  [showIf required (.finding "FTB placed a last day on its notice" shown),
   showIf (required && !shown) (.duty "FTB must include its determined last day on the notice of action."),
   showDate (actionDue x) "Check the mailing date, applicable OTA rule version, holidays and printed date.",
   showIf ((actionDue x).isSome && shown)
     (.finding "Printed day covers the ordinary filing window" (x.printedLastDay == actionDue x)),
   showIf true (match actionAppealTimely x with
     | some yes => .finding "Supplied filing date within the ordinary mailed-NOA deadline" yes
     | none => .missing "Dates for a written appeal following a valid NOA under the 2023 OTA rules.")]

def omittedDay : ActionLetter := ⟨⟨2025,4,1⟩,.california,none,[],some ⟨2025,5,1⟩⟩
def actionRule := ReviewEvidence.rule actionEvidence omittedDay

set_option maxRecDepth 20000 in
theorem omitted_notice_and_later_date :
    actionDue omittedDay = some ⟨2025,5,6⟩ ∧
    actionAppealTimely omittedDay = some true ∧
    actionAppealTimely {omittedDay with writtenAppealFiled := some ⟨2025,5,7⟩} = some false ∧
    actionAppealTimely {omittedDay with
      writtenAppealFiled := some ⟨2025,5,7⟩, printedLastDay := some ⟨2025,5,7⟩} = some true := by
  decide +kernel

inductive AppealChannel where
  | otaportal | otaFax | otaMail | directedByOTA
  | properMailMisdirected (receivedBeforeDue promptlyForwarded : Bool)
  | otherAddress
  deriving Repr, ToJson, FromJson

structure AppealContents where
  written : Bool
  identifiesPartiesAndRepresentativesWithContactInfo : Bool
  eachTaxpayerIdentifierAndPeriod : Bool
  factsAndReasons : Bool
  knownAmountsAtIssueAndConceded : Bool
  signedByAppellantOrRepresentative : Bool
  noticeIncludedIfPossible : Bool
  withinBriefLimitsOrPermission : Bool
  deriving Repr, ToJson, FromJson

def appealReady (x : AppealContents) :=
  x.written && x.identifiesPartiesAndRepresentativesWithContactInfo &&
  x.eachTaxpayerIdentifierAndPeriod && x.factsAndReasons && x.knownAmountsAtIssueAndConceded &&
  x.signedByAppellantOrRepresentative && x.noticeIncludedIfPossible && x.withinBriefLimitsOrPermission

structure AppealPacket where
  letter : ActionLetter
  channel : AppealChannel
  contents : AppealContents
  otaDefectNotice : Option Date
  grantedThrough : Option Date
  deriving Repr, ToJson, FromJson

def perfectThrough (x : AppealPacket) : Option Date := do
  let filed ← x.letter.writtenAppealFiled
  let sent ← x.otaDefectNotice
  guard (sent.valid && filed.stamp ≤ sent.stamp)
  let ordinary := plusDays 30 sent
  let last := x.grantedThrough.getD ordinary
  guard (last.valid && last.stamp ≥ ordinary.stamp)
  withClosures last (some x.letter.holidays)

def appealDelivery (x : AppealPacket) : Findings :=
  let timely := actionAppealTimely x.letter == some true && x.contents.written
  let routed := match x.channel with
    | .properMailMisdirected .. | .otherAddress => false
    | _ => true
  let discretionary := match x.channel with
    | .properMailMisdirected received forwarded => received && forwarded
    | _ => false
  let defect := timely && routed && !appealReady x.contents
  actionEvidence x.letter ++
  [showIf true (.reference "RTC §19046 two-copy Sacramento route and one copy to FTB on receipt. Gov. Code §15674 transfers adjudicatory functions to OTA."),
   showIf (actionDue x.letter).isSome (.reference "OTA §§30201–30202. Submit at appeal.ota.ca.gov, via OTA's prescribed mail, fax, or as directed. Retain filing evidence."),
   showIf (timely && discretionary) (.right "OTA may accept properly addressed correspondence misdelivered by the carrier."),
   showIf (!routed && !discretionary) (.finding "Delivery alone establishes filing under OTA §30202" false),
   showIf (timely && routed && appealReady x.contents) (.duty "Acknowledge the timely perfected appeal and notify all parties."),
   showIf defect (.duty "OTA must identify missing information in writing. Supply it within 30 days after notice or the good-cause extension. Failure permits dismissal.")] ++
  if defect then [showDate (perfectThrough x) "OTA defect notice and any extension granted."] else []

def filingSample : AppealPacket :=
  ⟨{omittedDay with printedLastDay := some ⟨2025,5,6⟩},.otaportal,
    ⟨true,true,true,true,true,false,true,true⟩,some ⟨2025,5,5⟩,none⟩
def deliveryRule := ReviewEvidence.rule appealDelivery filingSample

set_option maxRecDepth 20000 in
theorem incomplete_appeal_has_cure_period :
    actionAppealTimely filingSample.letter = some true ∧
    appealReady filingSample.contents = false ∧
    appealReady {filingSample.contents with signedByAppellantOrRepresentative := true} = true ∧
    perfectThrough filingSample = some ⟨2025,6,4⟩ ∧
    perfectThrough {filingSample with grantedThrough := some ⟨2025,6,10⟩} = some ⟨2025,6,10⟩ := by
  decide +kernel
end TaxLaw.ReviewProcedure
