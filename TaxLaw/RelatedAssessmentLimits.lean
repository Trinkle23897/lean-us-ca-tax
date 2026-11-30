import TaxLaw.OmittedIncomeAndAssessment
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)
open Remedy (Expiry)

def laterPeriod : Expiry → Expiry → Expiry
  | .noGeneralLimit, _ | _, .noGeneralLimit => .noGeneralLimit
  | .awaitsInformation, _ | _, .awaitsInformation => .awaitsInformation
  | .finite a, .finite b => .finite (Remedy.laterDate a b)
def periodStillOpen (today : Date) : Expiry → Bool
  | .finite d => today.stamp ≤ d.stamp
  | _ => true
theorem longer_ground_keeps_period_open (today : Date) (a b : Expiry) :
    periodStillOpen today (laterPeriod a b) ↔ periodStillOpen today a ∨ periodStillOpen today b := by
  cases a <;> cases b <;> simp [periodStillOpen,laterPeriod,Remedy.laterDate] <;> grind

structure USRevisionForIssue where
  change : AdjustmentNotice
  causedThisDeficiency : Bool
  exceedsAmendedSelfAssessment : Bool
  deriving Repr, ToJson, FromJson
def adjustmentPeriodForIssue (q : AssessmentFacts) (a : USRevisionForIssue)
    (prior : Expiry) : Option Expiry := do
  let c := a.change
  if !a.causedThisDeficiency then return prior
  guard (c.effective.valid && c.individualPart10 == (q.dates.returnDuty == .individualPart10) &&
    c.firstAdequateNoticeByTaxpayer.all Date.valid && c.firstAdequateNoticeByIRS.all Date.valid)
  if c.effective.stamp > q.asOf.stamp then return prior
  let available := fun (d : Date) => d.stamp ≤ q.asOf.stamp
  let basis := match prior with | .finite d => d | _ => c.effective
  let current := {c with
    firstAdequateNoticeByTaxpayer := c.firstAdequateNoticeByTaxpayer.filter available
    firstAdequateNoticeByIRS := c.firstAdequateNoticeByIRS.filter available
    otherEnd19057or19058or19065 := basis}
  match assessmentLimit current with
  | .outside => return prior
  | .anyTime =>
    let due ← reportChangeBy current
    return laterPeriod prior (if q.asOf.stamp ≤ due.stamp then .awaitsInformation else .noGeneralLimit)
  | .timely endDay =>
    if isAmended c && !a.exceedsAmendedSelfAssessment then return prior
    let d ← endDay
    return laterPeriod prior (.finite d)
  | .late endDay =>
    let d ← endDay
    return laterPeriod prior (.finite d)
  | .review => none

inductive ForeignInformationRule where
  | corporation19141x2 | reportingCorporation19141x5 | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure ForeignInformation where
  requiredUnder : ForeignInformationRule
  relatedToEventOrPeriod : Bool
  furnishedToFTB : Option Date
  deriving Repr, ToJson, FromJson
def foreignRelated (f : ForeignInformation) :=
  f.requiredUnder != .other && f.relatedToEventOrPeriod
def foreignIssuePeriod (q : AssessmentFacts) (base : Expiry) (f : ForeignInformation) : Option Expiry := do
  if !foreignRelated f then return base
  guard (f.furnishedToFTB.all Date.valid)
  let some d := f.furnishedToFTB.filter (fun d => d.stamp ≤ q.asOf.stamp)
    | return laterPeriod base .awaitsInformation
  let limit ← withClosures (Procedure.months d 48) q.holidayClosures
  return laterPeriod base (.finite limit)

inductive ConversionElection where
  | rtc24944 | irc1033 | none
  deriving Repr, DecidableEq, ToJson, FromJson
inductive ReplacementStatus where
  | replaced | intendsNotToReplace | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure ReplacementNotice where
  date : Date
  status : ReplacementStatus
  byTaxpayerAsPrescribed : Bool
  toFTB : Bool
  toSecretary : Bool
  deriving Repr, ToJson, FromJson
structure ConversionIssue where
  election : ConversionElection
  ftbSubstitutedForSecretary : Bool
  taxAttributableToGain : Bool
  gainRealizedThisYearCents : Nat
  replacementNotice : Option ReplacementNotice
  taxResultingFromElection : Bool
  qualifyingReplacementPropertyOrStockPurchased : Option Date
  lastGainYearBegan : Date
  lastYearFacts : Option AssessmentFacts
  lastYearRevision : Option USRevisionForIssue
  lastYearForeignInformation : List ForeignInformation
  deriving Repr, ToJson, FromJson
def gainIssue (i : ConversionIssue) :=
  i.election != .none && i.taxAttributableToGain && i.gainRealizedThisYearCents > 0
def earlierYearIssue (q : AssessmentFacts) (i : ConversionIssue) :=
  i.election != .none && i.taxResultingFromElection &&
    q.dates.periodEnding.stamp < i.lastGainYearBegan.stamp &&
    i.qualifyingReplacementPropertyOrStockPurchased.any
       (fun d => d.stamp < i.lastGainYearBegan.stamp && d.stamp ≤ q.asOf.stamp)
def replacementPeriod (q : AssessmentFacts) (i : ConversionIssue) : Option Expiry := do
  guard (i.election != .none)
  let some notice := i.replacementNotice | return .awaitsInformation
  guard notice.date.valid
  let state := i.election == .rtc24944
  let correctOffice := if state || i.ftbSubstitutedForSecretary then notice.toFTB else notice.toSecretary
  if !correctOffice || !notice.byTaxpayerAsPrescribed || notice.status == .other ||
      notice.date.stamp > q.asOf.stamp then return .awaitsInformation
  let d ← withClosures (Procedure.months notice.date (if state then 48 else 36)) q.holidayClosures
  return .finite d
def periodWithRevision (q : AssessmentFacts) (revised : Option USRevisionForIssue) : Option Expiry := do
  let base ← longerAssessment q
  let some r := revised | return base
  adjustmentPeriodForIssue q r base
def conversionExtension (q : AssessmentFacts) (i : ConversionIssue) : Option Expiry := do
  guard (q.asOf.valid && q.dates.periodEnding.valid && i.lastGainYearBegan.valid &&
    i.qualifyingReplacementPropertyOrStockPurchased.all Date.valid &&
    (gainIssue i || earlierYearIssue q i))
  let notice ← replacementPeriod q i
  if !earlierYearIssue q i then return notice
  let last ← i.lastYearFacts
  guard (last.asOf == q.asOf && last.dates.returnDuty == q.dates.returnDuty &&
    i.lastGainYearBegan.stamp ≤ last.dates.periodEnding.stamp)
  let longer ← periodWithRevision last i.lastYearRevision
  i.lastYearForeignInformation.foldlM (foreignIssuePeriod last) (laterPeriod longer notice)

-- One proposed mailing on asOf, for one taxable issue and year.
structure DeficiencyIssue where
  facts : AssessmentFacts
  noticeMailedToday : Bool
  corporation : Bool
  revision : Option USRevisionForIssue
  conversion : Option ConversionIssue
  taxUnderPart10Part11OrThisPart : Bool
  information : List ForeignInformation
  deriving Repr, ToJson, FromJson
def affectedConversion (q : DeficiencyIssue) :=
  q.conversion.filter (fun c => gainIssue c || earlierYearIssue q.facts c)
def conversionPeriod (q : DeficiencyIssue) := (affectedConversion q).bind (conversionExtension q.facts)
def afterConversion (q : DeficiencyIssue) (prior : Expiry) : Option Expiry := do
  if (affectedConversion q).isNone then return prior
  let more ← conversionPeriod q
  return laterPeriod prior more
def internationalPeriod (q : DeficiencyIssue) :=
  q.taxUnderPart10Part11OrThisPart && q.information.any foreignRelated
def noticePeriod (q : DeficiencyIssue) : Option Expiry := do
  let revised ← periodWithRevision q.facts q.revision
  let available ← afterConversion q revised
  if !internationalPeriod q then return available
  q.information.foldlM (foreignIssuePeriod q.facts) available

def revisedNpa : DeficiencyIssue :=
  ⟨npaFacts,true,true,none,none,true,[]⟩
def gainYearNotice : ConversionIssue :=
  ⟨.rtc24944,false,true,2000000,some ⟨⟨2025,1,7⟩,.replaced,true,true,true⟩,true,
    some ⟨2024,9,12⟩,⟨2021,1,1⟩,none,none,[]⟩
def conversionExample : DeficiencyIssue := {revisedNpa with conversion := some gainYearNotice}
def foreignExample : DeficiencyIssue :=
  {conversionExample with information := [⟨.corporation19141x2,true,some ⟨2026,2,2⟩⟩]}
theorem related_conversion_and_foreign_assessment :
    noticePeriod conversionExample = some (.finite ⟨2029,1,7⟩) ∧
    replacementPeriod npaFacts {gainYearNotice with election := .irc1033} = some (.finite ⟨2028,1,7⟩) ∧
    noticePeriod foreignExample = some (.finite ⟨2030,2,2⟩) ∧
    noticePeriod {conversionExample with information := [⟨.corporation19141x2,true,none⟩]} =
      some .awaitsInformation ∧
    noticePeriod {conversionExample with information := [⟨.corporation19141x2,false,none⟩]} =
      noticePeriod conversionExample := by decide +kernel
end TaxLaw.StateProcedureLaw
