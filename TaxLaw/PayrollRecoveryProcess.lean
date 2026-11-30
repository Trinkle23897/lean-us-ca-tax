import TaxLaw.MarketEntries
import TaxLaw.TrustDeposits
import TaxLaw.Redetermination

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

deriving instance DecidableEq for Payroll.Arrears
structure DepositProceeding where
  asOf : California.Date
  delay : Payroll.Delay
  depositPenaltyNotice : Option California.Date := none
  designated : Option California.Date := none
  duty : Bool
  willful : Bool
  unpaid : Nat
  honoraryVolunteer : Bool := false
  participated : Bool := false
  actualKnowledge : Bool := false
  anotherLiable : Bool := false
  jeopardy : Bool := false
  proposed : Option California.Date := none
  originalLimit : California.Date
  timelyProtest : Bool := false
  determined : Option California.Date := none
  demand : Option California.Date := none
  paid : Option California.Date := none
  paidDollars : Nat := 0
  minimumForSuit : Nat := 0
  claimed : Option California.Date := none
  validBondPosted : Option California.Date := none
  bondCents : Nat := 0
  denied : Option California.Date := none
  suit : Option California.Date := none
  finalized : Bool := false
  proportionateDollars : Nat := 0
  deriving Repr, ToJson, FromJson
def responsibleParty (x : DepositProceeding) : Payroll.Responsible :=
  let gap := x.proposed.map (fun d => civilDay (x.demand.getD x.asOf) - civilDay d)
  ⟨x.duty,x.willful,x.unpaid,x.honoraryVolunteer,x.participated,x.actualKnowledge,x.anotherLiable,x.jeopardy,gap⟩
def responsibleLimit (x : DepositProceeding) : Option California.Date :=
  match x.proposed with
  | none => some x.originalLimit
  | some d =>
    if x.jeopardy || d.stamp > x.originalLimit.stamp then some x.originalLimit else
    let first := Procedure.later x.originalLimit (some (California.Statute.plusDays 90 d))
    if !x.timelyProtest then some first else
    x.determined.map (fun t => Procedure.later first (some (California.Statute.plusDays 30 t)))
structure RecoveryDecision where
  deposit : Option Payroll.Arrears
  designation : Bool
  responsibleDollars : Nat
  noticeGate : Bool
  assessBy : Option California.Date
  bondCents : Nat
  stay : Bool
  contributionRight : Nat
  deriving Repr, DecidableEq, ToJson
def depositDiscipline (x : DepositProceeding) : RecoveryDecision :=
  let a := responsibleParty x
  let responsible := x.duty && x.willful && !Payroll.volunteerException a
  let penalty := if responsible then x.unpaid else 0
  let withinWindow (first second : Option California.Date) (days : Nat) :=
    first.any (fun fromDay => second.any (fun t => decide (civilDay fromDay ≤ civilDay t ∧ civilDay t ≤ civilDay fromDay+days)))
  let secured := 150*(penalty-x.paidDollars)
  let commenced := x.suit.any (fun t =>
    x.claimed.any (fun d => d.stamp ≤ t.stamp) && x.denied.all (fun d => civilDay t ≤ civilDay d+30))
  let notExpired := x.denied.all (fun d => civilDay x.asOf ≤ civilDay d+30)
  let stay := !x.jeopardy && Payroll.demandNow a && responsible && !x.finalized &&
    x.paidDollars ≥ x.minimumForSuit && x.paidDollars < penalty && x.bondCents == secured &&
    [x.paid,x.claimed,x.validBondPosted].all (fun e => withinWindow x.demand e 30) &&
    (commenced || notExpired)
  ⟨(Payroll.assess x.delay).toOption,withinWindow x.depositPenaltyNotice x.designated 89,penalty,
   Payroll.demandNow a,responsibleLimit x,secured,stay,
   if responsible && x.anotherLiable then x.paidDollars-x.proportionateDollars else 0⟩
def resolveDepositProcess (x : DepositProceeding) : Option RecoveryDecision := do
  let dates := [x.depositPenaltyNotice,x.designated,x.proposed,x.determined,x.demand,x.paid,x.claimed,
    x.validBondPosted,x.denied,x.suit]
  let follows (first second : Option California.Date) :=
    second.all (fun e => first.any (fun b => b.stamp ≤ e.stamp))
  guard (x.asOf.valid && x.originalLimit.valid && dates.all (fun t => t.all
      (fun d => d.valid && d.stamp ≤ x.asOf.stamp)) &&
    follows x.proposed x.determined && follows x.paid x.claimed && follows x.claimed x.denied &&
    follows x.claimed x.suit && x.paidDollars ≤ x.unpaid)
  return depositDiscipline x
def securedPayment : DepositProceeding :=
  { asOf := ⟨2026,6,1⟩, delay := Payroll.overdue 18, duty := true, willful := true, unpaid := 3000,
    proposed := some ⟨2026,3,1⟩, originalLimit := ⟨2026,4,2⟩, demand := some ⟨2026,5,1⟩,
    minimumForSuit := 100, paid := some ⟨2026,5,2⟩, paidDollars := 100, claimed := some ⟨2026,5,3⟩,
    validBondPosted := some ⟨2026,5,31⟩, bondCents := 435000 }
theorem bond_and_trust_stay :
    (depositDiscipline securedPayment).stay = true ∧
    (depositDiscipline {securedPayment with bondCents := 434999}).stay = false ∧
    (depositDiscipline {securedPayment with jeopardy := true}).stay = false :=
  by decide +kernel

def requiredDepositsRows (x : DepositProceeding) : TradeRows :=
  let v := depositDiscipline x
  let t := x.delay
  let valid := Payroll.applicable t
  let rate := Payroll.rate t
  let percent (n : Nat) := countIf (valid && rate == n) rate
  let ok (b : Bool) := traceIf b "Applicable condition"

  List.flatten
    [[[ratioIf valid (Payroll.assessedCents t) 100],
      [countIf valid rate],
      [countIf valid rate],
      [percent 2],
      [percent 5],
      [percent 10],
      [percent 15],
      [countIf t.daysFromDueToFirstDelinquencyNotice.isSome (t.daysFromDueToFirstDelinquencyNotice.getD 0+10)],
      [countIf t.daysFromDueToImmediateDemand.isSome (t.daysFromDueToImmediateDemand.getD 0)],
      [percent 15],
      [ratioIf valid (t.dueCents-t.depositedTimelyCents) 100],
      [ok (Payroll.discretionary t)],
      [ok t.meets7430AndReturnTimely]],
     List.replicate 3 [ok t.firstQuarterOrFirstDepositOnRequiredNewFrequency],
     [[ok t.meets7430AndReturnTimely],
      [checkIf true "Subtitle C"],
      [ok (t.inadvertent && t.firstDepositSentDirectToSecretary)],
      [traceIf (!v.designation) "Most recent periods"],
      [dateIf x.depositPenaltyNotice.isSome (California.Statute.plusDays 89 (x.depositPenaltyNotice.getD x.asOf))]]]

def responsibleChargeRows (x : DepositProceeding) : TradeRows :=
  let v := depositDiscipline x
  let a := responsibleParty x
  let liable := v.responsibleDollars > 0
  let trigger := !a.jeopardyFinding && x.proposed.any (fun p => p.stamp ≤ x.originalLimit.stamp)
  let ok (b : Bool) := traceIf b "Applicable condition"

  [[valueIf liable v.responsibleDollars, traceIf liable "No same-offense §6653 or chapter 68 subchapter A part II"],
   [ok x.proposed.isSome],
   [ok v.noticeGate],
   [dateIf v.assessBy.isSome (v.assessBy.getD x.originalLimit)],
   [dateIf trigger (California.Statute.plusDays 90 (x.proposed.getD x.originalLimit))],
   [dateIf (trigger && x.timelyProtest && x.determined.isSome) (California.Statute.plusDays 30 (x.determined.getD x.originalLimit))],
   [traceIf a.jeopardyFinding "Immediate collection"],
   [dateIf x.demand.isSome (California.Statute.plusDays 30 (x.demand.getD x.asOf))],
   [valueIf liable x.minimumForSuit],
   [ok x.claimed.isSome],
   [ratioIf liable v.bondCents 100],
   [traceIf v.stay "Stay remainder with injunction and counterclaim rights"],
   [dateIf x.denied.isSome (California.Statute.plusDays 30 (x.denied.getD x.asOf))],
   [ratioIf liable v.bondCents 100],
   [traceIf v.stay "Toll §6502"],
   [traceIf a.jeopardyFinding "Immediate collection"],
   [valueIf a.anotherPersonLiable v.contributionRight],
   [traceIf (v.contributionRight > 0) "Only by separate proceeding"],
   [traceIf (v.contributionRight > 0) "Only by separate proceeding"],
   [ok (Payroll.volunteerException a)],
   [ok a.honoraryVolunteerUnpaidExemptBoard],
   [ok (!a.participatedDayToDayOrFinancial)],
   [ok (!a.actualKnowledge)],
   [ok (!a.anotherPersonLiable)]]

def depositSanctionsCalcRule (k : String) (x : DepositProceeding) : Option (Resolution RecoveryDecision) := do
  guard (["US:6656","US:6672"].contains k)
  let r ← resolveDepositProcess x
  return .onlyWhen true r r

theorem depositSanctionsCalc_exact (k : String) (x : DepositProceeding) (r : RecoveryDecision) :
    resolve (depositSanctionsCalcRule k) x = some r ↔ permits (depositSanctionsCalcRule k) x r :=
  prescribed_effect _ _ _

inductive DepositSanctionsQuestion where
  | requiredDeposits (facts : DepositProceeding)
  | responsibleCharge (facts : DepositProceeding)
  deriving Repr, ToJson, FromJson

def depositSanctionsPlan : DepositSanctionsQuestion → Plan TradeEffect
  | .requiredDeposits x => ⟨"US:6656",requiredDepositsRows x⟩
  | .responsibleCharge x => ⟨"US:6672",responsibleChargeRows x⟩

abbrev depositSanctionsRule := readPlan depositSanctionsPlan
theorem depositSanctions_cases (k : String) (x : DepositSanctionsQuestion) (v : Judgments TradeEffect) :
    resolve (depositSanctionsRule k) x = some v ↔ permits (depositSanctionsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
