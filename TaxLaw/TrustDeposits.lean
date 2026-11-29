import TaxLaw.EmployerRecords
namespace TaxLaw.Payroll
open SourceReading Lean

def nextBankDay : Article "US:6302" :=
  ⟨direct (fun x : Bool × Nat => x.1 && x.2 ≥ 100000)
      (fun x => (x.2,1,"banking days for eighth-month rule of subsection (g)"))⟩
def propertyOfGovernment : Article "US:7501" :=
  ⟨direct (fun x : Bool × Nat => x.1) (fun q => ("held in trust for the US",q.2))⟩
structure Delinquent where
  subtitleCOr33AndPriorFailure : Bool
  handNoticeEffectiveNotCancelled : Bool
  collectibleAfterNotice : Nat
  actuallyCollected : Nat
def trustAccount : Article "US:7512" :=
  ⟨direct (fun x : Delinquent => x.subtitleCOr33AndPriorFailure && x.handNoticeEffectiveNotCancelled)
    (fun x => (x.collectibleAfterNotice,x.actuallyCollected,"separate trust account by end of second banking day until paid"))⟩

structure Delay where
  dueCents : Nat
  depositedTimelyCents : Nat
  daysUntilRemainingPaid : Nat
  daysFromDueToFirstDelinquencyNotice : Option Nat
  daysFromDueToImmediateDemand : Option Nat
  reasonableCauseAndNoWillfulNeglect : Bool
  inadvertent : Bool
  firstQuarterOrFirstDepositOnRequiredNewFrequency : Bool
  meets7430AndReturnTimely : Bool
  firstDepositSentDirectToSecretary : Bool
  granted6656cd : Bool
  singleUnpaidAmountPeriodsAndDueDatesVerified : Bool
  deriving Repr, ToJson, FromJson
def rate (x : Delay) :=
  let d := x.daysUntilRemainingPaid
  if d == 0 then 0
  else if x.daysFromDueToFirstDelinquencyNotice.any (fun k => k+10 < d) ||
     x.daysFromDueToImmediateDemand.any (· < d) then 15
  else if d ≤ 5 then 2 else if d ≤ 15 then 5 else 10
def discretionary (x : Delay) := x.inadvertent &&
  ((x.firstQuarterOrFirstDepositOnRequiredNewFrequency && x.meets7430AndReturnTimely) ||
    x.firstDepositSentDirectToSecretary)
def assessedCents (x : Delay) :=
  if x.reasonableCauseAndNoWillfulNeglect || (discretionary x && x.granted6656cd) then 0
  else ((x.dueCents-x.depositedTimelyCents)*rate x+50)/100
structure Arrears where
  percent : Nat
  mayWaive : Bool
  amountCents : Nat
  deriving Repr, ToJson
def deposit (v : Delay) : Arrears := ⟨rate v,discretionary v,assessedCents v⟩
def applicable (v : Delay) :=
  v.singleUnpaidAmountPeriodsAndDueDatesVerified &&
    (v.depositedTimelyCents ≥ v.dueCents || v.daysUntilRemainingPaid > 0) &&
    (!v.granted6656cd || discretionary v)
def underdeposit : Article "US:6656" := ⟨direct applicable deposit⟩
def assess (v : Delay) : Except String Arrears :=
  if applicable v then .ok (deposit v) else .error "Review timing, allocation, relief and amount of deposit."
def overdue (d : Nat) (waived := false) : Delay :=
  ⟨2500000,500000,d,some 7,none,false,true,true,true,false,waived,true⟩
theorem authority_not_exercised :
    discretionary (overdue 17) = true ∧ assessedCents (overdue 17) = 200000 ∧
    assessedCents (overdue 18) = 300000 ∧ assessedCents (overdue 18 true) = 0 := by decide +kernel

structure Responsible where
  dutyAccountAndPay : Bool
  willfulDefault : Bool
  amountUnpaid : Nat
  honoraryVolunteerUnpaidExemptBoard : Bool
  participatedDayToDayOrFinancial : Bool
  actualKnowledge : Bool
  anotherPersonLiable : Bool
  jeopardyFinding : Bool
  writtenNoticeAppropriateDaysBeforeDemand : Option Nat
def volunteerException (q : Responsible) := q.honoraryVolunteerUnpaidExemptBoard &&
    !q.participatedDayToDayOrFinancial && !q.actualKnowledge && q.anotherPersonLiable
def demandNow (q : Responsible) :=
  q.jeopardyFinding || q.writtenNoticeAppropriateDaysBeforeDemand.any (60 ≤ ·)
def responsibleAssessment : Article "US:6672" :=
  ⟨direct (fun x : Responsible => x.dutyAccountAndPay && x.willfulDefault && !volunteerException x)
    (fun q => (q.amountUnpaid,demandNow q))⟩
def assessablePenalty : Article "US:6671" :=
  ⟨direct (fun q : Bool × Bool × Nat => q.1)
     (fun (_,noticeAndDemand,amount) =>
       ("assess and collect as tax",if noticeAndDemand then some amount else none))⟩
theorem last_person (q : Responsible) (sole : q.anotherPersonLiable = false) :
    volunteerException q = false := by simp [volunteerException,sole]
theorem demand_wait (q : Responsible) (d : Nat) (n : q.writtenNoticeAppropriateDaysBeforeDemand = some d)
    (h : q.jeopardyFinding = false) :
    demandNow q = true ↔ 60 ≤ d := by simp [demandNow,n,h]
end TaxLaw.Payroll
