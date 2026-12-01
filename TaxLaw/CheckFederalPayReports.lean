import TaxLaw.CheckAlternatives

namespace TaxLaw.CheckFederalPayReports
open Lean StatutoryCheck

/-- One reporting channel in calendar 2025. Test the last payment:
    cumulative counts and amounts include that payment. -/
inductive Channel where
  | fixedNonemployee | services | thirdPartyNetwork | wages
  deriving Repr, ToJson, FromJson, DecidableEq

structure Document where
  timelyFiledOrFurnished : Bool
  totalIncludesTipsAndOvertime : Bool
  otherFieldsCompleteAndCorrect : Bool
  separateTipsAndJob : Bool
  separateOvertime : Bool
  deriving Repr, ToJson, FromJson
structure Activity where
  cumulativeCents : Nat
  lastPaymentCents : Nat
  networkCount : Nat
  cashTipsCents : Nat
  qualifiedOvertimeCents : Nat
  missingTIN : Bool
  operativeIncorrectTINNotice : Bool
  priorYear6041Or6041AReturnNeeded : Bool
  priorYearReportableWithholdingNeeded : Bool
  priorYearReportableNetworkPayment : Bool
  alreadyWithheldBackup : Bool
  informationReturn : Document
  payeeCopy : Document
  deriving Repr, ToJson, FromJson

def threshold (k : Channel) (p : Activity) : Bool := match k with
  | .fixedNonemployee | .services => p.cumulativeCents ≥ 60000
  | .thirdPartyNetwork => p.networkCount > 200 && p.cumulativeCents > 2000000
  | .wages => true
def carry (k : Channel) (p : Activity) := match k with
  | .fixedNonemployee | .services =>
    p.priorYear6041Or6041AReturnNeeded || p.priorYearReportableWithholdingNeeded
  | .thirdPartyNetwork => p.priorYearReportableNetworkPayment
  | .wages => false

def Withhold (k : Channel) (p : Activity) : Prop :=
  (p.missingTIN ∨ p.operativeIncorrectTINNotice) ∧
  (((k = .fixedNonemployee ∨ k = .services) ∧
      (59999 < p.cumulativeCents ∨ p.priorYear6041Or6041AReturnNeeded ∨ p.priorYearReportableWithholdingNeeded)) ∨
    (k = .thirdPartyNetwork ∧
      ((201 ≤ p.networkCount ∧ 2000001 ≤ p.cumulativeCents) ∨ p.priorYearReportableNetworkPayment)))

def backup (k : Channel) (p : Activity) :=
  k != .wages && (p.missingTIN || p.operativeIncorrectTINNotice) && (threshold k p || carry k p)

theorem thresholds (k : Channel) (p : Activity) : backup k p = true ↔ Withhold k p := by
  cases k <;> simp [backup,Withhold,threshold,carry] <;> grind

inductive Review where
  | complete | transitionRelief | assessOtherDefects
  deriving Repr, ToJson, DecidableEq
def verify (tips overtime : Bool) (d : Document) :=
  if !d.timelyFiledOrFurnished || !d.totalIncludesTipsAndOvertime || !d.otherFieldsCompleteAndCorrect then
    Review.assessOtherDefects
  else if (tips && !d.separateTipsAndJob) || (overtime && !d.separateOvertime) then .transitionRelief
  else .complete
def Record (tip time : Bool) (d : Document) (v : Review) : Prop :=
  let baseline := d.timelyFiledOrFurnished ∧ d.totalIncludesTipsAndOvertime ∧ d.otherFieldsCompleteAndCorrect
  let detail := (tip → d.separateTipsAndJob) ∧ (time → d.separateOvertime)
  (¬baseline ∧ v = .assessOtherDefects) ∨ (baseline ∧
    ((detail ∧ v = .complete) ∨ (¬detail ∧ v = .transitionRelief)))

theorem relief_limited (t o : Bool) (d : Document) (r : Review) : verify t o d = r ↔ Record t o d r := by
  simp [verify,Record]
  grind

structure Instructions where
  backupOnLastCents : Nat
  reportGrossCents : Nat
  stateTipsAndOccupation : Bool
  stateOvertime : Bool
  return6721 : Review
  copy6722 : Review
  deriving Repr, ToJson, DecidableEq

def instructions (k : Channel) (p : Activity) : Instructions :=
  let t := p.cashTipsCents != 0
  let o := (k == .wages || k == .fixedNonemployee) && p.qualifiedOvertimeCents != 0
  ⟨if backup k p then (24*p.lastPaymentCents+50)/100 else 0,
   p.cumulativeCents,t,o,verify t o p.informationReturn,verify t o p.payeeCopy⟩

def Statements (k : Channel) (p : Activity) (v : Instructions) : Prop :=
  ((Withhold k p ∧ 100*v.backupOnLastCents ≤ 24*p.lastPaymentCents+50 ∧
    24*p.lastPaymentCents < 100*v.backupOnLastCents+50) ∨
   (¬Withhold k p ∧ v.backupOnLastCents = 0)) ∧
  v.reportGrossCents = p.cumulativeCents ∧
  (v.stateTipsAndOccupation = true ↔ p.cashTipsCents > 0) ∧
  (v.stateOvertime = true ↔ (k = .wages ∨ k = .fixedNonemployee) ∧ p.qualifiedOvertimeCents > 0) ∧
  Record v.stateTipsAndOccupation v.stateOvertime p.informationReturn v.return6721 ∧
  Record v.stateTipsAndOccupation v.stateOvertime p.payeeCopy v.copy6722

theorem all_fields (k : Channel) (p : Activity) (v : Instructions) :
    instructions k p = v ↔ Statements k p v := by
  have wt (a : Nat) : (24*p.lastPaymentCents+50)/100 = a ↔
      100*a ≤ 24*p.lastPaymentCents+50 ∧ 24*p.lastPaymentCents < 100*a+50 := by omega
  have tips (b : Bool) : (b = true ↔ p.cashTipsCents > 0) ↔ b = (p.cashTipsCents != 0) := by
    cases b <;> simp <;> omega
  have hours (b : Bool) :
      (b = true ↔ (k = .wages ∨ k = .fixedNonemployee) ∧ p.qualifiedOvertimeCents > 0) ↔
        b = ((k == .wages || k == .fixedNonemployee) && p.qualifiedOvertimeCents != 0) := by
    cases b <;> cases k <;> simp <;> omega
  cases v
  simp only [instructions,Statements,← thresholds,← relief_limited,tips,hours]
  by_cases w : backup k p <;> simp [w,wt] <;> grind

def consistent (k : Channel) (p : Activity) :=
  p.lastPaymentCents > 0 && p.lastPaymentCents ≤ p.cumulativeCents &&
    p.cashTipsCents+p.qualifiedOvertimeCents ≤ p.cumulativeCents &&
    (k != .thirdPartyNetwork || p.networkCount > 0)
private def checkLedger : Outcome Instructions := .needs "Check annual totals and the final payment."

def files (k : Channel) (p : Activity) : Prop :=
  k = .wages ∨ p.alreadyWithheldBackup ∨ Withhold k p ∨
  ((k = .fixedNonemployee ∨ k = .services) ∧ 60000 ≤ p.cumulativeCents) ∨
  (k = .thirdPartyNetwork ∧ 201 ≤ p.networkCount ∧ 2000001 ≤ p.cumulativeCents)

def report (k : Channel) (p : Activity) : Outcome Instructions :=
  if !consistent k p then checkLedger
  else if threshold k p || p.alreadyWithheldBackup || backup k p then .ordinary (instructions k p)
  else .outside
def Filing (k : Channel) (p : Activity) (y : Outcome Instructions) : Prop :=
  (¬consistent k p ∧ y = checkLedger) ∨ (consistent k p ∧
   ((¬files k p ∧ y = .outside) ∨ (files k p ∧ ∃ v, Statements k p v ∧ y = .ordinary v)))

theorem reporting_agrees (k : Channel) (p : Activity) (y : Outcome Instructions) :
    report k p = y ↔ Filing k p y := by
  have h : (threshold k p || p.alreadyWithheldBackup || backup k p) = true ↔ files k p := by
    cases k <;> simp [files,threshold,← thresholds] <;> grind
  simp [Filing,report,← all_fields,← h]
  grind

def payee : Activity :=
  ⟨2000001,10000,201,8000,0,true,false,false,false,false,false,
    ⟨true,true,true,false,false⟩,⟨true,false,true,false,false⟩⟩
def payment (k : Channel) := rule (Filing k) (report k) (reporting_agrees k) payee

def backupProgram := rule (fun z y => Filing z.1 z.2 y) (fun z => report z.1 z.2)
  (fun z => reporting_agrees z.1 z.2) (Channel.thirdPartyNetwork,payee)

theorem platform_and_penalty :
    report .thirdPartyNetwork payee =
      .ordinary ⟨2400,2000001,true,false,.transitionRelief,.assessOtherDefects⟩ ∧
    report .thirdPartyNetwork {payee with cumulativeCents := 2000000} = .outside ∧
    report .thirdPartyNetwork {payee with networkCount := 200} = .outside ∧
    backup .thirdPartyNetwork {payee with networkCount := 200,priorYearReportableNetworkPayment := true} = true ∧
    backup .services {payee with cumulativeCents := 60000} = true ∧
    backup .services {payee with cumulativeCents := 59999} = false := by decide +kernel

end TaxLaw.CheckFederalPayReports
