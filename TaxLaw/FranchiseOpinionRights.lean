import TaxLaw.ExciseReimbursement
import TaxLaw.TaxRuling

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

-- Adjudicate the attributable amounts separately for each action.
-- Event numbers increase in chronological order, including within a day.
structure AdviceAction where
  position : Nat
  reasonablyRelied : Bool
  taxCents : Nat
  penaltiesAndAdditionsCents : Nat
  interestCents : Nat
  deriving Repr, ToJson, FromJson
structure AdviceRecord where
  requestForThisPersonOrByRepresentative : Bool
  recipientSeeksOwnRelief : Bool
  specificTaxabilityQuestionInWriting : Bool
  fullyDescribedActivity : Bool
  materialMisstatementOrOmission : Bool
  expresslyRequestedLegalRuling : Bool
  chiefCounselRuling : Bool
  signedByChiefOrDesignee : Bool
  writtenAnswerOnTaxabilityOrConditions : Bool
  relianceCausedUntimelyReturnOrPayment : Bool
  relianceCausedNonremittance : Bool
  transaction : Nat
  adviceReceived : Nat
  writtenRetractionOrChangeSent : Option Nat
  statutoryOrCaseLawChangedConsequences : Bool
  basedOnFederalInterpretation : Bool
  federalChangeAlteredConsequences : Bool
  changedFactsAlteredConsequences : Bool
  requestCopyFiled : Bool
  adviceCopyFiled : Bool
  signedSwornGroundsFiled : Bool
  suppliedRequiredInformation : Bool
  boardItselfMakesFindings : Bool
  staffMakesFindings : Bool
  action : AdviceAction
  deriving Repr, ToJson, FromJson
def appropriateRequest (q : AdviceRecord) :=
  q.requestForThisPersonOrByRepresentative && q.specificTaxabilityQuestionInWriting &&
    q.fullyDescribedActivity && (!q.chiefCounselRuling || q.expresslyRequestedLegalRuling)
def properAnswer (q : AdviceRecord) :=
  q.writtenAnswerOnTaxabilityOrConditions && (!q.chiefCounselRuling || q.signedByChiefOrDesignee)
def federalChange (q : AdviceRecord) :=
  q.basedOnFederalInterpretation && q.federalChangeAlteredConsequences
def changedAdvice (q : AdviceRecord) :=
  q.statutoryOrCaseLawChangedConsequences || federalChange q || q.changedFactsAlteredConsequences
def priorRetraction (q : AdviceRecord) := q.writtenRetractionOrChangeSent.any (· ≤ q.transaction)
def actionAfter (q : AdviceRecord) := q.adviceReceived < q.action.position && q.action.reasonablyRelied
def rulingPapers (q : AdviceRecord) :=
  q.requestCopyFiled && q.adviceCopyFiled && q.signedSwornGroundsFiled && q.suppliedRequiredInformation
def stateRuling (q : AdviceRecord) : TraderRights.Ruling :=
  ⟨if q.chiefCounselRuling then .FTBChiefCounsel else .FTBStaff,
   q.recipientSeeksOwnRelief && appropriateRequest q,properAnswer q,actionAfter q,false,false,
   q.fullyDescribedActivity && !q.materialMisstatementOrOmission,q.writtenAnswerOnTaxabilityOrConditions,
   q.relianceCausedUntimelyReturnOrPayment && q.relianceCausedNonremittance,
   priorRetraction q || changedAdvice q,rulingPapers q,q.boardItselfMakesFindings,q.staffMakesFindings,
   q.action.taxCents,q.action.penaltiesAndAdditionsCents,q.action.interestCents⟩
def rulingMeetsConditions (q : AdviceRecord) :=
  TraderRights.specific (stateRuling q) &&
    (if q.chiefCounselRuling then q.boardItselfMakesFindings else q.staffMakesFindings)
def stateAdviceRows (src : String) (q : AdviceRecord) : Plan Effect :=
  let eligible := rulingMeetsConditions q
  let chief := q.chiefCounselRuling && eligible
  let other := !q.chiefCounselRuling && eligible
  let r := TraderRights.reductions (stateRuling q)
  let provide (b : Bool) := directRow (q.recipientSeeksOwnRelief && !b)
  ⟨src,[
    directRow eligible "May relieve the portion of the assessments attributable to this action.",
    [clause chief False (.instruction "Chief Counsel ruling and findings by the board itself permit principal and related relief."),
     clause chief False (.cents r.discretionaryTaxMaxCents),
     clause chief False (.cents r.discretionaryAdditionsAndInterestMaxCents)],
    [clause other False (.instruction "With staff findings only related interest, additions and penalties may be waived."),
     clause other False (.cents r.discretionaryAdditionsAndInterestMaxCents)],
    directRow (TraderRights.specific (stateRuling q)) "All applicable reliance, transaction and filing conditions satisfied.",
    directRow (appropriateRequest q) "Sufficient request by the person or representative, including express request for a legal ruling if sought.",
    directRow (properAnswer q) "Written taxability advice with any required Chief Counsel signature.",
    directRow q.relianceCausedNonremittance "Failure to remit due tax in reasonable reliance.",
    directRow (!priorRetraction q) "Transaction preceded any written notice rescinding or modifying advice.",
    directRow (changedAdvice q) "Later change to the tax consequences precludes relief.",
    directRow q.statutoryOrCaseLawChangedConsequences "Consequences altered by statute or case law.",
    directRow (federalChange q) "Federal interpretation underlying the advice changed.",
    directRow q.changedFactsAlteredConsequences "Consequences altered by material changes in taxpayer circumstances.",
    provide (rulingPapers q) "Complete the relief application.",
    provide (q.requestCopyFiled && q.adviceCopyFiled) "File request and response copies.",
    provide q.signedSwornGroundsFiled "File grounds signed under penalty of perjury.",
    provide q.suppliedRequiredInformation "Provide other information required by the board.",
    directRow (!q.recipientSeeksOwnRelief) "Reliance is personal to the requesting taxpayer.",
    directRow q.writtenAnswerOnTaxabilityOrConditions "Warn of possible changes under (b)(5) and the taxpayer's duty to remain aware of them.",
    directRow q.materialMisstatementOrOmission "Material omission or misrepresentation excludes this section.",
    directRow (!(actionAfter q)) "Exclude assessments from this action outside the post-receipt reliance limit.",
    directRow q.chiefCounselRuling "Issue Chief Counsel rulings under published guidelines."]⟩
def stateOpinion : AdviceRecord :=
  ⟨true,true,true,true,false,true,true,true,true,true,true,20,5,none,false,false,false,false,
    true,true,true,true,true,true,⟨8,true,15000,1700,654⟩⟩
theorem advice_principal_and_scope :
    (TraderRights.reductions (stateRuling stateOpinion)).discretionaryTaxMaxCents = 15000 ∧
    (TraderRights.reductions (stateRuling {stateOpinion with chiefCounselRuling := false})).discretionaryTaxMaxCents = 0 ∧
    rulingMeetsConditions {stateOpinion with signedByChiefOrDesignee := false} = false ∧
    rulingMeetsConditions {stateOpinion with adviceReceived := 8} = false ∧
    rulingMeetsConditions {stateOpinion with federalChangeAlteredConsequences := true} :=
  by decide +kernel

inductive Guidance where
  | regulation | legalRuling | notice | informationRelease | announcement
  | chiefCounselRuling | determinationLetter | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure AppealFee where
  expense : HearingExpense
  representationFee : Bool
  representativeWorksForFreeOrNominalFee : Bool
  payableToIndividualRepresentativeOrEmployer : Bool
  deriving Repr, ToJson, FromJson
structure BoardFees where
  appealBeforeEqualizationBoard : Bool
  reimbursementClaimFiledWithBoard : Bool
  boardFoundUnreasonable : Bool
  resolvedBeforeWrittenFTBPosition : Bool
  guidance : Guidance
  issuedToTaxpayer : Bool
  applicableGuidanceIgnored : Bool
  presumptionRebutted : Bool
  noticeOrDenial : FeeClock
  triggerDate : Date
  mixedIssues : Bool
  fees : List AppealFee
  awardCents : Option Nat
  publicFrom : Option Date
  effective : Option Date
  deriving Repr, ToJson, FromJson
def publishedInstrument (q : BoardFees) :=
  [Guidance.regulation,.legalRuling,.notice,.informationRelease,.announcement].contains q.guidance
def individualInstrument (q : BoardFees) :=
  q.issuedToTaxpayer && (q.guidance == .chiefCounselRuling || q.guidance == .determinationLetter)
def presumedUnjustified (q : BoardFees) :=
  (publishedInstrument q || individualInstrument q) && q.applicableGuidanceIgnored && !q.presumptionRebutted
def feeOperative (f : AppealFee) :=
  f.expense.incurred.valid && civilDay ⟨1999,10,10⟩ + 180 < civilDay f.expense.incurred
def nominalRepresentation (f : AppealFee) :=
  f.representationFee && f.representativeWorksForFreeOrNominalFee && f.payableToIndividualRepresentativeOrEmployer
def appealExpenseAllowed (q : BoardFees) (f : AppealFee) :=
  let i := f.expense
  TraderRights.supported true
   ⟨i.relatesToHearing && feeOperative f && clockApplies true q.noticeOrDenial && q.triggerDate.valid &&
      q.triggerDate.stamp < i.incurred.stamp,
    !q.mixedIssues || i.staffUnreasonableOnIssue,i.reasonableCents,i.incurredCents,nominalRepresentation f⟩
def expenseEntitlement (q : BoardFees) :=
  q.appealBeforeEqualizationBoard && q.reimbursementClaimFiledWithBoard &&
    q.boardFoundUnreasonable && !q.resolvedBeforeWrittenFTBPosition
def appealCeiling (q : BoardFees) :=
  if expenseEntitlement q then (q.fees.map (appealExpenseAllowed q)).sum else 0
def boardExpenseRows (src : String) (q : BoardFees) : Plan Effect :=
  let covered := q.appealBeforeEqualizationBoard
  let entitled := expenseEntitlement q
  let maxCents := appealCeiling q
  let publicPeriod := q.effective.any fun d => q.publicFrom.any fun p =>
    d.valid && p.valid && civilDay p + 10 ≤ civilDay d
  ⟨src,[
    [clause entitled False (.instruction "Entitled to reasonable appeal fees and expenses subject to issue, timing and amount restrictions."),
     clause entitled False (.cents maxCents)],
    directRow (covered && !q.reimbursementClaimFiledWithBoard) "File the claim with the State Board of Equalization.",
    directRow (covered && q.boardFoundUnreasonable) "The board found staff action unreasonable in its sole discretion.",
    directRow covered "Use the qualifying appeal-expense definition.",
    directRow (covered && q.resolvedBeforeWrittenFTBPosition) "Exclude costs of a case resolved before submission of FTB's written position.",
    directRow (entitled && q.fees.any nominalRepresentation)
       "For qualifying nominal or free representation, reasonable fees may exceed fees incurred if paid to the representative or employer.",
    directRow covered "Consider whether FTB established substantial justification.",
    [clause (covered && presumedUnjustified q) False (.instruction "Presume lack of substantial justification, subject to rebuttal.")],
    directRow (publishedInstrument q || individualInstrument q) "Instrument belongs to the published-guidance definition.",
    directRow (publishedInstrument q) "Generally published instrument.",
    directRow (individualInstrument q) "Chief Counsel ruling or determination letter issued to a taxpayer.",
    [clause (entitled && q.awardCents.any (· ≤ maxCents)) False (.cents (q.awardCents.getD 0)),
     clause (entitled && !q.awardCents.any (· ≤ maxCents)) False (.review "Obtain a board determination within the allowable limit.")],
    directRow covered "Count only expenses incurred after notice of proposed deficiency or jeopardy assessment, or refund denial.",
    directRow (covered && q.mixedIssues) "Limit reimbursement to issues for which FTB staff were unreasonable.",
    directRow (q.awardCents.isSome && !publicPeriod) "Provide ten days of public availability before the proposed determination takes effect.",
    [clause (q.fees.any (fun f => !feeOperative f)) False
      (.review "Apply the prior version or verify dates for items incurred through the 180th day after October 10, 1999.")]]⟩

def nominalAppeal : BoardFees :=
  ⟨true,true,true,false,.notice,false,true,false,.refundDenial,⟨2025,6,1⟩,true,
    [⟨⟨⟨2025,6,2⟩,true,true,false,0,5000⟩,true,true,true⟩],some 5000,none,none⟩
theorem presumption_is_separate_from_finding :
    appealCeiling nominalAppeal = 5000 ∧
    presumedUnjustified {nominalAppeal with boardFoundUnreasonable := false} ∧
    appealCeiling {nominalAppeal with boardFoundUnreasonable := false} = 0 ∧
    appealCeiling {nominalAppeal with resolvedBeforeWrittenFTBPosition := true} = 0 :=
  by decide +kernel

end TaxLaw.StateProcedureLaw
