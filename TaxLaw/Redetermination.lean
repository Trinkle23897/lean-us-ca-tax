import TaxLaw.Procedure

namespace TaxLaw.Procedure
open Lean California

structure Petition where
  underCoveredArticles : Bool
  againstPayerInPart : Bool
  directInterest : Bool
  challengesHazardousClassification : Bool
  noticeDay : Nat
  submitted : Option Nat
  otherTimelyPetition : Bool
  deriving Repr, FromJson, ToJson

structure Filing where
  lastDay : Nat
  standingHere : Bool
  timelyPetition : Bool
  routeWasteIssueToDirector : Bool
  determinationFinalAtEndOfPeriod : Bool
  deriving Repr, DecidableEq, ToJson

def filing (interested waste : Bool) (p : Petition) : Filing :=
  let diverted := waste && p.challengesHazardousClassification
  let eligible := p.againstPayerInPart || (interested && p.directInterest)
  let accepts := p.underCoveredArticles && !diverted && eligible
  let filed := accepts && p.submitted.any (withinDays p.noticeDay 30)
  ⟨p.noticeDay+30,accepts,filed,diverted,p.underCoveredArticles && !filed && !p.otherTimelyPetition⟩

def redetermine (interested waste : Bool) : Rule Petition Filing :=
  whenTrue (·.underCoveredArticles) (filing interested waste)

theorem late_final (p : Petition) (direct waste : Bool)
    (other : p.otherTimelyPetition = false) (here : p.underCoveredArticles)
    (late : p.submitted = some (p.noticeDay+31)) :
    (filing direct waste p).determinationFinalAtEndOfPeriod := by
  simp [filing,other,here,late,withinDays]

structure Grounds where
  written : Bool
  specific : Bool
  amendmentDay : Nat
  orderIssued : Option Nat

def proper (g : Grounds) := g.written && g.specific
def moreGrounds (g : Grounds) := !g.orderIssued.any (fun n => n ≤ g.amendmentDay)
def petitionGrounds : Rule Grounds (Bool × Bool) := all (fun g => (proper g,moreGrounds g))
def claimGrounds : Rule Grounds Bool := all proper

theorem not_on_issue_day (g : Grounds) (d : Nat) (h : g.orderIssued = some d) :
    moreGrounds g = true ↔ g.amendmentDay < d := by simp [moreGrounds,h]

structure Hearing where
  mustReconsider : Bool
  mustHearOrally : Bool
  noticeDaysTimeAndPlace : Nat
  expresslyWritten : Bool
  mustUseSection : String
  continuanceAsNecessary : Bool

def hear (written : Bool) (sectionRef : String) : Rule (Bool × Bool) Hearing :=
  -- Proper timely petition and oral hearing requested in petition.
  whenTrue (·.1) (fun t => ⟨true,t.2,if t.2 then 10 else 0,written,sectionRef,true⟩)

def finality (service : String) : Rule Nat (Nat × String) :=
  all (fun daySpecifiedServiceGiven => (daySpecifiedServiceGiven+30,service))

def serviceMode (required : Bool) (service : String) : Rule Bool (Bool × String) :=
  whenTrue id (fun _ => (required,service))

def penaltyTen (cents : Nat) := (cents+5)/10

inductive Remittance where | ordinary | boardWithCopy | controllerFiledWithBoardWithCopy
  deriving DecidableEq, Repr, ToJson

structure Mature where
  determinationUnderCoveredArticles : Bool
  finalDay : Nat
  paidWhenDue : Bool
  amountDeterminedCents : Nat
  interestAndPenaltiesIncludedCents : Nat

structure Payable where
  dueDay : Nat
  penaltyAddedCents : Nat
  remit : Remittance
  boardMustSupplyCopy : Bool

def balanceDue (exclusive : Bool) (destination : Remittance) (p : Mature) : Payable :=
  let base := p.amountDeterminedCents - if exclusive then p.interestAndPenaltiesIncludedCents else 0
  ⟨p.finalDay,if p.paidWhenDue then 0 else penaltyTen base,destination,destination != .ordinary⟩

def payWhenFinal (exclusive : Bool) (destination : Remittance) : Rule Mature Payable :=
  whenTrue (·.determinationUnderCoveredArticles) (balanceDue exclusive destination)

theorem exclude_additions (day principal added : Nat) :
    (balanceDue true .ordinary ⟨true,day,false,principal+added,added⟩).penaltyAddedCents =
      penaltyTen principal := by simp [balanceDue]

def negligence : Rule (Nat × Bool) Nat :=
  -- If ANY part is attributable to negligence or intentional
  -- disregard, the penalty applies to the whole determination.
  whenTrue (·.2) (fun t => penaltyTen t.1)

inductive Clock where
  | sales | noAdditionalLimit | returnDue | feeDue | monthAfterQuarter
  | secondMonthAfter | laterOfNextMonthAndFiling
  deriving DecidableEq

structure Increase where
  stillOpen : Bool
  claimAsserted : Date
  hearing : Date
  firstDeficiencyOrReturnDueOrPeriodEnd : Date
  recordsProducedOrActualFiling : Option Date
  grossAndPricesByQuarterCents : List Nat
  applicableStatutoryPenaltyOriginalOrIncreased : List String
  -- A mutual waiver of the three/eight year period only.
  mutualSalesWaiver : Bool
  deriving FromJson, ToJson, Repr

def smallReceipts (x : Increase) :=
  !x.grossAndPricesByQuarterCents.isEmpty &&
    x.grossAndPricesByQuarterCents.all (fun n => n < 1000000000)

def later (a : Date) (b : Option Date) : Date :=
  match b with | none => a | some d => if d.stamp > a.stamp then d else a

def monthEndAfter (d : Date) (n : Nat) := months {d with day := 31} n

def expires (mode : Clock) (x : Increase) : Option Date :=
  let start := x.firstDeficiencyOrReturnDueOrPeriodEnd
  let records := x.recordsProducedOrActualFiling
  match mode with
  | .sales => some (months (later start records) (if smallReceipts x then 36 else 96))
  | .noAdditionalLimit => none
  | .returnDue | .feeDue => some (months start 96)
  | .monthAfterQuarter => some (months (monthEndAfter start 1) 96)
  | .secondMonthAfter => some (months (monthEndAfter start 2) 96)
  | .laterOfNextMonthAndFiling => some (months (later (monthEndAfter start 1) records) 96)

structure Authority where
  nominalDeadline : Option Date
  timeLimitRemoved : Bool
  mayIncrease : Bool
  mustSpecifyBasisIfIncreasing : Bool
  mayDecrease : Bool
  deriving Repr, DecidableEq, ToJson

def exceptionToClock (mode : Clock) (cited : List String) (x : Increase) :=
  (mode == .sales && x.mutualSalesWaiver) ||
    x.applicableStatutoryPenaltyOriginalOrIncreased.any cited.contains

def changeBy (mode : Clock) (x : Increase) (exceptLimit : Bool) : Authority :=
  let endDate := expires mode x
  let inTime := exceptLimit || !endDate.any (fun d => d.stamp < x.claimAsserted.stamp)
  let may := x.stillOpen && inTime && x.claimAsserted.stamp ≤ x.hearing.stamp
  ⟨endDate,exceptLimit,may,may && mode == .sales,x.stillOpen⟩

def increase (mode : Clock) (cited : List String) : Rule Increase Authority :=
  overridden (exceptionToClock mode cited)
    (fun x => changeBy mode x false) (fun x => changeBy mode x true)

def salesIncrease := increase .sales ["6485","6514"]

theorem never_after_hearing (mode : Clock) (cited : List String) (x : Increase)
    (h : x.hearing.stamp < x.claimAsserted.stamp) :
    (branch (increase mode cited) x).mayIncrease = false := by
  unfold branch increase overridden; split <;> simp [changeBy, Nat.not_le.mpr h]

theorem exact_ten_million (x : Increase) (h : 1000000000 ∈ x.grossAndPricesByQuarterCents) :
    smallReceipts x = false := by
  cases a : smallReceipts x
  · rfl
  · simp only [smallReceipts,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at a
    have := a.2 _ h
    omega

def limitation (x : Increase) : Except String Authority := do
  if x.grossAndPricesByQuarterCents.isEmpty || !x.claimAsserted.valid2025 ||
      !x.hearing.valid || !x.firstDeficiencyOrReturnDueOrPeriodEnd.valid ||
      x.firstDeficiencyOrReturnDueOrPeriodEnd.stamp > x.claimAsserted.stamp ||
      x.recordsProducedOrActualFiling.any (fun d => !d.valid || d.stamp > x.claimAsserted.stamp) ||
      x.applicableStatutoryPenaltyOriginalOrIncreased.any (fun s => !(["6485","6514"].contains s)) then
    throw "Supply every quarter in cents, requested records date and penalty under §6485 or §6514 only"
  if x.mutualSalesWaiver && (!x.stillOpen || x.claimAsserted.stamp > x.hearing.stamp) then
    throw "Review whether a separate waiver could affect hearing or finality limits"
  return branch salesIncrease x

def fourYears (hit : Bool) : Increase :=
  ⟨true,⟨2025,5,14⟩,⟨2025,5,15⟩,⟨2021,2,1⟩,some ⟨2021,4,1⟩,
    [if hit then 1000000000 else 999999999],[],false⟩

theorem one_cent :
    (branch salesIncrease (fourYears false)).mayIncrease = false ∧
    (branch salesIncrease (fourYears true)).mayIncrease = true := by decide +kernel

structure JeopardyHearing where
  coveredDetermination : Bool
  seeksExcessDelayOfSaleForIrreparableInjuryReleaseOrStay : Bool
  properWrittenFactualAndLegalGrounds : Bool
  daysAfterService : Nat
  requiredSecurityWithin10Days : Bool
  goodCauseForDelay : Bool
  authorityAllowsLate : Bool

structure HearingStatus where
  mayAcceptLate : Bool
  mayHaveHearing : Bool
  canStaySaleOfLaterSeizure : Bool
  noGeneralStayForLackOfDeposit : Bool
  securitySection : String
  preservesFinalityPenaltyInterestUnder : String

def jeopardyHearing (deposit finalSection : String) : Rule JeopardyHearing HearingStatus :=
  whenTrue (fun x => x.coveredDetermination && x.seeksExcessDelayOfSaleForIrreparableInjuryReleaseOrStay &&
    x.properWrittenFactualAndLegalGrounds) (fun x =>
    let timely := decide (x.daysAfterService ≤ 30)
    let late := !timely && x.goodCauseForDelay
    let admitted := timely || (late && x.authorityAllowsLate)
    ⟨late,admitted,admitted,admitted && !x.requiredSecurityWithin10Days,deposit,finalSection⟩)

end TaxLaw.Procedure
