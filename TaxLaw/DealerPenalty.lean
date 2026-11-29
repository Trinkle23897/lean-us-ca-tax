import TaxLaw.DealerAdvance
import TaxLaw.CarrierPrepay
namespace TaxLaw.Merchants
open SourceReading Procedure Lean

def nearest (n percent : Nat) := (n*percent+50)/100
inductive Status where
  | satisfied
  | lateBeforeLastDay (prepaidCents : Nat)
  | missedTimelyQuarter (ninetyPercentCents : Nat)
  | deficiency (shortCents : Nat)
  | quarterAlsoLate
  deriving ToJson, Repr, DecidableEq
structure ErrorFacts where
  due6471 : Bool
  due6471_5 : Bool
  how : Status
  negligenceOrIntentionalDisregard : Bool
  subject6484_6485_6511_6514or6591 : Bool

def aggravated (x : ErrorFacts) :=
  x.negligenceOrIntentionalDisregard && !x.subject6484_6485_6511_6514or6591
def smallFine (x : ErrorFacts) :=
  match x.how with
  | .lateBeforeLastDay n => if x.due6471 then nearest n 6 else 0
  | .missedTimelyQuarter n => if (x.due6471 || x.due6471_5) && !aggravated x then nearest n 6 else 0
  | _ => 0
def bigFine (x : ErrorFacts) :=
  if (x.due6471 || x.due6471_5) && aggravated x then
    match x.how with
    | .missedTimelyQuarter n | .deficiency n => nearest n 10
    | _ => 0
  else 0
def paidLate : Article "CA:6476" :=
  ⟨direct (fun x => match x.how with | .lateBeforeLastDay _ => x.due6471 | _ => false) smallFine⟩
def missed : Article "CA:6477" :=
  ⟨direct (fun x => match x.how with | .missedTimelyQuarter _ => x.due6471 || x.due6471_5 | _ => false) smallFine⟩
def careless : Article "CA:6478" :=
  ⟨direct (fun x => bigFine x > 0) (fun x =>
    (bigFine x,"Due by deficiency procedure. Finality and petition under Article 5."))⟩
theorem never_both (x : ErrorFacts) : smallFine x = 0 ∨ bigFine x = 0 := by
  unfold bigFine smallFine
  cases x.how <;> grind

structure ReturnError where
  taxExcludingPrepayments : Nat
  underEFTArticle : Bool
  lateReturn : Bool
  wrongMethodCents : Nat
  lateCentsExcludingDeterminations : Nat
  adjustedAnnualBPForMonthsOrFragments : List Nat
def cap (x : ReturnError) := nearest x.taxExcludingPrepayments 10
def remittancePenalty (x : ReturnError) :=
  min (cap x) ((if x.lateReturn then cap x else 0) +
    nearest (x.lateCentsExcludingDeterminations + if x.underEFTArticle then x.wrongMethodCents else 0) 10)
def extra (x : ReturnError) := (remittancePenalty x, Insurers.simpleCents x.lateCentsExcludingDeterminations
  false x.adjustedAnnualBPForMonthsOrFragments)
def notElectronic : Article "CA:6591" :=
  ⟨direct (fun x => !x.underEFTArticle) extra⟩
def onAdvance (prepay lateFine wrongMethod : Nat) :=
  min (nearest prepay 6) (lateFine + nearest wrongMethod 6)
theorem capped (x : ReturnError) (advance late wrong : Nat) :
    remittancePenalty x ≤ cap x ∧ onAdvance advance late wrong ≤ nearest advance 6 := by
  exact ⟨Nat.min_le_left _ _,Nat.min_le_left _ _⟩

structure ReliefFacts where
  penaltyNumber : String
  failureTimelyReturnOrPay : Bool
  inaccurate6452_05 : Bool
  cause : Cause
  event : Emergency
def canExcuse (q : ReliefFacts) :=
  q.failureTimelyReturnOrPay &&
    ["6452.05","6476","6477","6479.3","6480.4","6511","6565","6591","7051.2","7073","7074"].contains q.penaltyNumber ||
    q.inaccurate6452_05 && q.penaltyNumber == "6591.3"
def penaltyRelief : Article "CA:6592" :=
  ⟨direct canExcuse (fun q =>
    let emergency := q.event.governorStateOfEmergencyInArea && window q.event
    (excused q.cause, emergency,filingOutstanding q.cause && !emergency))⟩
def dueInterest (relief6476or6477 : Bool) (principal : Nat) (annualBP : List Nat) :=
  if relief6476or6477 then Insurers.simpleCents principal false annualBP else 0
def replaces : Article "CA:6592.5" :=
  ⟨direct (fun q : Bool × Nat × List Nat => q.1)
    (fun q => (q.2.1,dueInterest true q.2.1 q.2.2))⟩
end TaxLaw.Merchants
