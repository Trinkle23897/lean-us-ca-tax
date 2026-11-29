import TaxLaw.CarrierPrepay
namespace TaxLaw.Insurers
open Lean SourceReading

structure Finding where
  causeFound : Bool
  beyondControlFound : Bool
  ordinaryCareNoWillfulNeglect : Bool
  statementUnderPerjury : Bool
  disasterFound : Bool
  reliefGrantedByBoard : Bool
  interestReliefGrantedByBoard : Bool
  deriving Repr, ToJson, FromJson
def supported (p : Finding) := p.ordinaryCareNoWillfulNeglect && p.statementUnderPerjury
def mayForgiveLate (p : Finding) := supported p && p.causeFound && p.beyondControlFound
def forgiveLate (p : Finding) := mayForgiveLate p && p.reliefGrantedByBoard
def forgiveTransfer (p : Finding) := supported p && (p.causeFound || p.beyondControlFound)
def forgiveInterest (p : Finding) := supported p && p.disasterFound && p.interestReliefGrantedByBoard
def penaltyPower : Article "CA:12636" :=
  ⟨direct (fun p : Finding × Nat => [12258,12287,12631,12632,12633].contains p.2)
    (fun p => (mayForgiveLate p.1,forgiveLate p.1))⟩
def interestPower : Article "CA:12637" :=
  ⟨direct (fun p : Finding × Nat => [12258,12287,12307,12631,12632].contains p.2)
    (fun p => (supported p.1 && p.1.disasterFound,forgiveInterest p.1))⟩

structure Transfer where
  electronic : Bool
  startedOrOtherDate : Nat
  nextBankingDay : Nat
  creditedByBank : Nat
  deriving Repr, FromJson, ToJson
def settlement (q : Transfer) :=
  if !q.electronic || q.creditedByBank ≤ q.nextBankingDay then q.startedOrOtherDate else q.creditedByBank
def tenth (c : Nat) := (c+5)/10
def methodPenalty (annual due : Nat) (q : Transfer) (p : Finding) :=
  if mustTransfer annual && !q.electronic && !forgiveTransfer p then tenth due else 0

def electronicTransfer : Article "CA:12602" :=
  ⟨direct (fun _ => true) (fun x : Nat × Nat × Transfer × Finding =>
    (mustTransfer x.1,settlement x.2.2.1,methodPenalty x.1 x.2.1 x.2.2.1 x.2.2.2))⟩

inductive Liability where
  | installment | ordinary | ocean | retaliation | additionalSea | deficiency | estimated
  deriving Repr, DecidableEq, ToJson, FromJson
def deficiency (k : Liability) := k == .deficiency || k == .estimated
def defaultPenalty (late : Bool) (due : Nat) (finding : Finding) :=
  if late && !forgiveLate finding then tenth due else 0

structure Pay where
  kind : Liability
  annualForThresholdCents : Nat
  requiredPrincipalCents : Nat
  method : Transfer
  originalDueDay : Nat
  operativeDueDay : Nat
  nextBusinessDayAfterDue : Nat
  annualDueDay : Nat
  findings : Finding
  inequityFound : Bool
  dailyRequested : Bool
  allPenaltiesRelieved : Bool
  annualBPEachStartedMonth : List Nat
  annualBPEachDay : List Nat
  daysRatesAndCompetentAgencyFindingsEstablished : Bool
  deriving Repr, ToJson, FromJson

-- Days are serial dates with a shared origin; the anniversary dates and
-- first payable day of an assessment must be established independently.
def useDaily (p : Pay) :=
  p.method.electronic && !deficiency p.kind && p.inequityFound && p.dailyRequested &&
    p.allPenaltiesRelieved && settlement p.method == p.nextBusinessDayAfterDue
def endDay (p : Pay) :=
  if p.kind == .installment then min p.annualDueDay (settlement p.method) else settlement p.method
def delinquent (p : Pay) := decide (p.operativeDueDay < settlement p.method)
def payablePenalty (p : Pay) := defaultPenalty (delinquent p) p.requiredPrincipalCents p.findings
def dailyInterest : Article "CA:12631.5" := ⟨direct (fun _ => true) useDaily⟩

structure PaidLate where
  paidOn : Nat
  interestThrough : Nat
  interestDaily : Bool
  owedInterestCents : Nat
  latePenaltyCents : Nat
  methodPenaltyCents : Nat
  deriving Repr, ToJson, DecidableEq
def lateCharge (p : Pay) : Except String PaidLate := do
  let t := p.method
  let m := methodPenalty p.annualForThresholdCents p.requiredPrincipalCents t p.findings
  let l := payablePenalty p
  let d := useDaily p
  let days := endDay p-p.originalDueDay
  if !p.daysRatesAndCompetentAgencyFindingsEstablished ||
    (t.electronic && (t.nextBankingDay ≤ t.startedOrOtherDate || t.creditedByBank < t.startedOrOtherDate)) ||
    p.nextBusinessDayAfterDue ≤ p.operativeDueDay || p.originalDueDay > p.operativeDueDay ||
    (p.kind == .installment && p.annualDueDay < p.operativeDueDay) ||
    (p.allPenaltiesRelieved && (m+l > 0 || !forgiveLate p.findings)) ||
    (d && p.annualBPEachDay.length != days) ||
    (!d && days > 0 && p.annualBPEachStartedMonth.isEmpty) then
    throw "Provide verified banking, business and unextended dates, agency findings and exact covered interest periods."
  let rates := if d then p.annualBPEachDay else p.annualBPEachStartedMonth
  let i := if days == 0 || forgiveInterest p.findings then 0 else simpleCents p.requiredPrincipalCents d rates
  return ⟨settlement t,endDay p,d,i,l,m⟩

def installmentCharge : Article "CA:12258" :=
  ⟨direct (fun _ => true) (fun r : Sum Pay (Plan × Nat × Nat) =>
    match r with
    | .inl p => Sum.inl (if p.kind == Liability.installment then some (lateCharge p) else none)
    | .inr (q,service,serialReceived) => Sum.inr
      (if lateCoverage q service then some (managedRevenue q,serialReceived+30,100) else none))⟩
def retaliationDue : Article "CA:12287" :=
  ⟨direct (fun p => p.kind == .retaliation || p.kind == .additionalSea)
    (fun p => (annualDay 2025 (p.kind == .additionalSea),lateCharge p))⟩
def ordinaryDue : Article "CA:12631" :=
  ⟨direct (fun p => p.kind == .ordinary || p.kind == .ocean) lateCharge⟩
def assessmentDue : Article "CA:12632" := ⟨direct (fun p => deficiency p.kind) lateCharge⟩

def paidExample (settled : Nat) (relieved orderedDaily := false) : Pay :=
  let finding : Finding := ⟨true,relieved,true,true,false,relieved,false⟩
  ⟨.ordinary,3200000,1000000,⟨true,100,101,settled⟩,100,100,101,100,finding,
    true,orderedDaily,relieved,[underpaymentBP 700],[underpaymentBP 700],true⟩
def oneLate (adjusted : Bool) : Pay :=
  {paidExample 102 true adjusted with method := ⟨true,101,102,102⟩}
def byCheck (cause : Bool) : Pay :=
  {paidExample 101 with
    method := ⟨false,101,0,0⟩, findings := ⟨cause,false,true,true,false,false,false⟩}

theorem transfer_grace (q : Transfer) (b : q.electronic) :
    (q.creditedByBank ≤ q.nextBankingDay → settlement q = q.startedOrOtherDate) ∧
    (q.creditedByBank > q.nextBankingDay → settlement q = q.creditedByBank) := by
  simp [settlement,b]; omega

theorem distinct_relief (x : Finding) (h : supported x && x.causeFound && !x.beyondControlFound) :
    forgiveTransfer x = true ∧ forgiveLate x = false := by
  simp [forgiveLate,forgiveTransfer,mayForgiveLate] at *; grind

theorem daily_excludes_assessment (p : Pay) (h : deficiency p.kind) :
    useDaily p = false := by simp [useDaily,h]
end TaxLaw.Insurers
