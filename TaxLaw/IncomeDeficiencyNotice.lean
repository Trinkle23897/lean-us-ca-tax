import TaxLaw.ContestedDeficiency
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)
open California.Statute (plusDays)

inductive ExaminationData where
  | originalOrAmended
  | routineElectronicLineItems (schedulesIncluded : Bool)
  | destroyed | unlocated (afterReasonableSearch : Bool) | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure ProposedIncomeTax where
  account : DeficiencyAccount
  proposedOn : Date
  data : ExaminationData
  copyRequestedOn : Option Date
  copyFurnishedOn : Option Date
  reasonableCauseForMoreTime : Bool
  extensionGranted : Bool
  examinedDataOrCopy : Bool
  arbitraryOrWithoutFoundation : Bool
  noticeMailedToTaxpayer : Bool
  uspsDeliveryDateMark : Bool
  reasonsStated : Bool
  computationShown : Bool
  lastDayIncluded : Bool
  jointSpouses : Bool
  eitherReportedSeparateResidences : Bool
  duplicateOriginalMailedToEach : Bool
  closures : Option (List Date)
  deriving Repr, ToJson, FromJson
def filedIncomeReturn (q : ProposedIncomeTax) :=
  (q.account.part == 10 || q.account.part == 11) && q.account.shownOnControllingReturn.isSome
def needsProposal (q : ProposedIncomeTax) :=
  filedIncomeReturn q && (deficiencyFigures q.account).any (fun f => f.shown < f.required)
def missingReturnCopy (q : ProposedIncomeTax) :=
  q.data == .destroyed || q.data == .unlocated true
def copyProductionDay (q : ProposedIncomeTax) : Option Date := do
  let d ← q.copyRequestedOn
  guard (d.valid && missingReturnCopy q)
  withClosures (plusDays (if q.reasonableCauseForMoreTime && q.extensionGranted then 60 else 30) d) q.closures
def dispensedWithData (q : ProposedIncomeTax) :=
  (copyProductionDay q).any fun day =>
    day.stamp < q.proposedOn.stamp && q.copyFurnishedOn.all (fun c => c.valid && day.stamp < c.stamp)
def examinationMet (q : ProposedIncomeTax) :=
  let original := q.data == .originalOrAmended || q.data == .routineElectronicLineItems true
  let replacement := q.copyFurnishedOn.any (fun d => d.valid && d.stamp ≤ q.proposedOn.stamp)
  dispensedWithData q || (q.examinedDataOrCopy && (original || replacement))
def proposalCopies (q : ProposedIncomeTax) :=
  Disputes.mailings q.jointSpouses q.eitherReportedSeparateResidences
def noticeSafeguards (q : ProposedIncomeTax) :=
  needsProposal q && q.proposedOn.valid && q.proposedOn.year ≥ 2001 &&
    examinationMet q && !q.arbitraryOrWithoutFoundation && q.reasonsStated && q.computationShown &&
    q.noticeMailedToTaxpayer && (q.proposedOn.year < 2008 || q.uspsDeliveryDateMark) &&
    (proposalCopies q == 1 || q.duplicateOriginalMailedToEach)
def deficiencyNoticeRows (src : String) (q : ProposedIncomeTax) : Plan Effect :=
  let required := needsProposal q
  let issued := q.proposedOn.valid && q.noticeMailedToTaxpayer
  let anyNotice := required || issued
  let dataRule := required && q.proposedOn.valid && q.proposedOn.year ≥ 2001
  let mark := required && q.proposedOn.valid && q.proposedOn.year ≥ 2008
  let deadline := anyNotice && q.proposedOn.valid && q.proposedOn.year ≥ 2000
  let missing := dataRule && missingReturnCopy q
  let day := copyProductionDay q
  let rows := if src == "19031" then
    [directRow ([10,11].contains q.account.part)
        "FTB may proceed under this article or Article 5 commencing at §19081 regardless of whether it requires an amended return under §18622."]
   else if src == "19032" then
    [directRow (filedIncomeReturn q) "Examine the filed return and determine the correct tax as soon as practicable."]
   else if src == "19033" then
    [[clause required False (.instruction "The examined tax exceeds tax shown on the original or amended return. Mail a proposed deficiency notice, including after a §18622 adjustment."),
      clause (required && q.arbitraryOrWithoutFoundation) False (.instruction "An arbitrary or unfounded determination is forbidden."),
      clause required False (.cents ((californiaDeficiency q.account).getD 0)),
      clause (required && issued && !noticeSafeguards q) False (.review "Review the applicable examination, foundation, content and mailing requirements.")],
     [clause dataRule (dispensedWithData q) (.instruction "Examine the original or amended return or related electronic return data."),
      clause (dataRule && examinationMet q) False (.instruction "The data examination or missing-record exception is satisfied.")],
     [clause missing False (.instruction "Ask for a paper or electronic copy. Allow 30 days and up to a further 30 days for reasonable cause."),
      clause (missing && day.isSome) False (.deadline (day.getD q.proposedOn)),
      clause (missing && dispensedWithData q) False (.instruction "Failure to produce the copy within the permitted time removes the examination requirement.")],
     directRow (dataRule && q.data == .routineElectronicLineItems true)
       "Routinely stored electronic line items of the return and accompanying schedules qualify.",
     directRow dataRule "The 2000 amendments apply to notices issued beginning January 1, 2001.",
     directRow mark "Mail with a postal marking on the letter, package or postcard dating delivery to USPS.",
     directRow mark "The postmark amendment applies to deficiency notices issued beginning January 1, 2008."]
   else if src == "19034" then
    [directRow anyNotice "State the reasons for and computation of each proposed deficiency.",
     [clause deadline False (.instruction "Include FTB's last day for written protest under §19041."),
      clause (deadline && !q.lastDayIncluded) False (.instruction "Omitting that date alone does not invalidate an otherwise valid notice.")],
     directRow deadline "These amendments apply to notices mailed after December 31, 1999."]
   else
    [[clause (anyNotice && q.jointSpouses) (proposalCopies q == 2) (.instruction "One joint notice to the spouses is permitted."),
      clause (anyNotice && proposalCopies q == 2) False (.instruction "Upon separate-residence notice by either spouse, mail each spouse a duplicate original.")]]
  ⟨src,rows⟩
inductive AncillaryItem where
  | interest | penalty | taxAddition | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure AncillaryAssessment where
  part : String
  item : AncillaryItem
  imposedCents : Nat
  deriving Repr, ToJson, FromJson
def ancillaryAssessmentRows (src : String) (q : AncillaryAssessment) : Plan Effect :=
  let applies := ["10","10.2","11"].contains q.part && q.item != .other && q.imposedCents > 0
  ⟨src,[[clause applies False (.instruction "Notwithstanding contrary provisions, assess and collect this charge as a deficiency."),
        clause applies False (.cents q.imposedCents)]]⟩
def lostReturnNotice : ProposedIncomeTax :=
  ⟨deficiencyExample,⟨2025,5,31⟩,.destroyed,some ⟨2025,3,31⟩,none,true,true,false,
    false,true,true,true,true,false,true,true,true,none⟩
theorem return_copy_and_spouse_notice :
    let q := lostReturnNotice
    copyProductionDay q = some ⟨2025,5,30⟩ ∧ noticeSafeguards q ∧
    !noticeSafeguards {q with proposedOn := ⟨2025,5,30⟩} ∧
    !noticeSafeguards {q with copyFurnishedOn := some ⟨2025,5,30⟩} ∧
    !noticeSafeguards {q with duplicateOriginalMailedToEach := false} ∧
    noticeSafeguards {q with lastDayIncluded := true} = noticeSafeguards q :=
    by decide +kernel
end TaxLaw.StateProcedureLaw
