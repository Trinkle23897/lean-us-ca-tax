import TaxLaw.LiteralDispatch
namespace TaxLaw.LiteralLaw
open Lean
-- Local Article 2 of the sales and use tax refund chapter.
-- Filing content is not enough to establish a valid Article 1
-- claim. A judgment, if given, is a separate fact.
def salesRules : List Code := [
  .prevention .sales,.prior ⟨.determined,.articleAt 6901⟩,.notice (.waiver 6901),
  .silence (.board true false),.allocate .sales,.accrual .sales,.litigant ⟨.board,false,.amount⟩]
structure Challenge where
  grounds : GroundRecord
  remainderOfTimelyArticle1FilingConfirmed : Bool
  steps : CourtSteps
  injunction : Process
  byOrInNameOfAssignee : Bool
  claimantPaid : Bool
  principalJudgment : Option Nat
  debts : List Arrear
  illegalCollectionPortions : List InterestPiece
  deriving Repr,ToJson,FromJson
def dueArticleOne (a : Challenge) :=
  a.steps.refundOrCredit && a.steps.claimRoutes.contains (.articleAt 6901) &&
  goodRecord a.grounds && contentOk .sales a.grounds && a.remainderOfTimelyArticle1FilingConfirmed
def recoveryCase (a : Challenge) : CourtRecovery :=
  ⟨true,true,true,false,false,dueArticleOne a,a.steps.claimRoutes⟩
def salePlaintiff (a : Challenge) : Plaintiff :=
  ⟨true,true,a.steps.defendantOrStatutorySuccessor,a.byOrInNameOfAssignee,false,false,false,!a.claimantPaid⟩
def filingBar (a : Challenge) := priorBar ⟨.determined,.articleAt 6901⟩ (recoveryCase a)
def plaintiffBar (a : Challenge) := judgmentBar ⟨.board,false,.amount⟩ (salePlaintiff a)
def mayReach (a : Challenge) := filingBar a == .noBarHere && plaintiffBar a == .noBarHere &&
   (onNotice (.waiver 6901) a.steps || beforeNotice (.board true false) a.steps)
theorem necessary_and_alternative (a : Challenge) :
    mayReach a ↔ dueArticleOne a ∧ a.steps.defendantOrStatutorySuccessor = .board ∧
      ¬a.byOrInNameOfAssignee ∧ a.claimantPaid ∧
      (InTimeOnNotice (.waiver 6901) a.steps ∨ AfterSilence (.board true false) a.steps) := by
  unfold mayReach filingBar plaintiffBar
  simp [refund_prerequisite,judgment_parties,PriorBasis,recoveryCase,targets,
    JudgmentBasis,salePlaintiff,BarRule,assignee,authority_after_notice,may_treat_denied,dueArticleOne];grind

def salesAward (a : Challenge) : Judgment :=
  ⟨a.principalJudgment.isSome,a.principalJudgment.getD 0,1,a.debts⟩
def credited (x : InterestPiece) : Bool := match x.disposition with | .credited _ => true | _ => false
def typeAmount (xs : List InterestPiece) (credit : Bool) :=
   ((xs.filter (fun z => credited z == credit)).map InterestPiece.foundIllegalCents).sum
def issuesAccounted (a : Challenge) : Bool :=
  match allocate .sales (salesAward a) with
  | .noAward => a.illegalCollectionPortions.isEmpty
  | .allocated c r _ => mayReach a && a.steps.court.competentCaliforniaCourt &&
       c+r ≤ a.steps.recoverySought && typeAmount a.illegalCollectionPortions true ≤ c &&
       typeAmount a.illegalCollectionPortions false ≤ r &&
       a.illegalCollectionPortions.all (fun q => q.judgment && q.disposition.last.stamp ≥ a.steps.brought.stamp)
structure JudgmentAccount where
  injunction : ReliefBar
  suitBar : Restriction
  afterMailing : NoticeResult
  beforeMailing : SilentResult
  limitsOnJudgment : Restriction
  meetsSpecifiedLocalTests : Bool
  distribution : Payment
  interestOnEnteredPortionsOnly : List InterestRight
  deriving Repr,ToJson
def recordSuit (a : Challenge) (b : NoticeResult) (w : SilentResult) (ps : List InterestRight) : JudgmentAccount :=
  ⟨prevent .sales a.injunction,filingBar a,b,w,plaintiffBar a,mayReach a,
    allocate .sales (salesAward a),ps⟩
theorem award_separate (x : Challenge) (b : NoticeResult) (w : SilentResult) (ps : List InterestRight)
   (noJudgment : x.principalJudgment = none) :
   (recordSuit x b w ps).distribution = .noAward := by simp [recordSuit,allocate,salesAward,noJudgment]

def salesJustice (q : Challenge) : Except String JudgmentAccount := do
  let some b := afterMail (.waiver 6901) q.steps | throw "Check legal dates, the sequence on a shared date, and disallowed amount."
  let some w := silent (.board true false) q.steps | throw "Review date of claim."
  if !issuesAccounted q || !goodRecord q.grounds then
    throw "Check the class, antecedent conditions, actual judgment, jurisdiction and its allocation."
  let some interest := q.illegalCollectionPortions.mapM (rateFor .sales)
    | throw "Review illegal principal, agency-selected date and credit or warrant."
  return recordSuit q b w interest
end TaxLaw.LiteralLaw
