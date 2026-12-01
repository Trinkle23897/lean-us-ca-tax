import TaxLaw.CheckCaliforniaCalendarPowers
import TaxLaw.BusinessDays

namespace TaxLaw.CheckCalifornia
open Lean StatutoryCheck California

/-- Published CDTFA rates per final liability since January 1, 2013. Units are cents. -/
def recoveryTariff (balance : Nat) : Nat :=
  if balance ≤ 25000 then 0 else if balance ≤ 200000 then 19000
  else if balance ≤ 5000000 then 57000 else 95000

def recoveryRate (b n : Nat) : Prop :=
  (b < 25001 ∧ n = 0) ∨
  (25001 ≤ b ∧ b ≤ 200000 ∧ n = 19000) ∨
  (200001 ≤ b ∧ b ≤ 5000000 ∧ n = 57000) ∨
  (5000001 ≤ b ∧ n = 95000)

theorem recoveryRate_agrees (b n : Nat) : recoveryTariff b = n ↔ recoveryRate b n := by
  unfold recoveryRate recoveryTariff
  split <;> grind

inductive RecoveryHold where
  | clear | federalAccount | uiAccount | sundryWithhold | stopDemand | activeBankruptcy
  | discharged | pendingWriteOff | writtenOff | livePaymentPlan
  deriving Repr, ToJson, FromJson, DecidableEq

structure CauseFindings where
  reasonableCause : Bool
  circumstancesBeyondControl : Bool
  ordinaryCareExercised : Bool
  willfulNeglect : Bool
  deriving Repr, ToJson, FromJson

def reasonableFailure (x : CauseFindings) : Bool :=
  x.reasonableCause && x.circumstancesBeyondControl && x.ordinaryCareExercised && !x.willfulNeglect

def excuses (x : CauseFindings) : Prop :=
  ¬x.willfulNeglect ∧ x.ordinaryCareExercised ∧ x.reasonableCause ∧ x.circumstancesBeyondControl

theorem reasonableFailure_agrees (x : CauseFindings) : reasonableFailure x = true ↔ excuses x := by
  simp [reasonableFailure,excuses]; grind

/-- Snapshot of one liability at its proposed or actual assessment date.
    The last fields record the later request for relief and the agency's findings. -/
structure CostAssessment where
  account : Account
  assessment : Date
  due : Date
  latestEffectiveDemandMailedToObligor : Option Date
  warnedOfCollectionAndRecoveryFee : Bool
  unpaidPrincipalCents : Nat
  unpaidInterestCents : Nat
  unpaidPenaltyCents : Nat
  unpaidOtherCentsExcludingReinstatementAndCollectionCosts : Nat
  reinstatementAndCollectionCostsCents : Nat
  finalBilling : Bool
  cdtfaHoldAtAssessment : RecoveryHold
  /-- Required under the BOE rule. For CDTFA, an express different cost finding
      has to support the published schedule. -/
  reasonableCostsSetByAgencyCents : Option Nat
  seeksRelief : Bool
  filedFactsUnderPenaltyOfPerjury : Bool
  agencyFindings : Option CauseFindings
  deriving Repr, ToJson, FromJson

def debtForFee (x : CostAssessment) : Nat :=
  x.unpaidPrincipalCents + x.unpaidInterestCents + x.unpaidPenaltyCents +
    x.unpaidOtherCentsExcludingReinstatementAndCollectionCosts

def cdtfaCollectible (x : CostAssessment) : Bool :=
  x.finalBilling && x.cdtfaHoldAtAssessment == .clear &&
    x.latestEffectiveDemandMailedToObligor.any (fun d => civilDay x.assessment ≥ civilDay d + 91)

def mayBillCdtfa (x : CostAssessment) : Prop :=
  (∃ d, x.latestEffectiveDemandMailedToObligor = some d ∧ civilDay x.assessment - civilDay d > 90) ∧
    x.cdtfaHoldAtAssessment = .clear ∧ x.finalBilling

theorem mayBillCdtfa_agrees (x : CostAssessment) :
    cdtfaCollectible x = true ↔ mayBillCdtfa x := by
  unfold cdtfaCollectible mayBillCdtfa
  cases x.latestEffectiveDemandMailedToObligor <;> simp; grind

def demandedCosts (x : CostAssessment) : Bool :=
  x.warnedOfCollectionAndRecoveryFee &&
    x.latestEffectiveDemandMailedToObligor.any (fun d => d.year ≥ 2011 && d.stamp ≤ x.assessment.stamp)

def warningRequired (x : CostAssessment) : Prop :=
  ∃ d, x.latestEffectiveDemandMailedToObligor = some d ∧ 2011 ≤ d.year ∧
    d.stamp ≤ x.assessment.stamp ∧ x.warnedOfCollectionAndRecoveryFee

theorem demandedCosts_agrees (x : CostAssessment) :
    demandedCosts x = true ↔ warningRequired x := by
  unfold demandedCosts warningRequired
  cases x.latestEffectiveDemandMailedToObligor <;> simp; grind

def grossRecovery (p : Account) (x : CostAssessment) : Nat :=
  if !demandedCosts x then 0
  else if p = .privateRail then x.reasonableCostsSetByAgencyCents.getD 0
  else if cdtfaCollectible x then recoveryTariff (debtForFee x) else 0

def lawfulGross (p : Account) (x : CostAssessment) (n : Nat) : Prop :=
  (¬warningRequired x ∧ n = 0) ∨ (warningRequired x ∧
   ((p = .privateRail ∧ n = x.reasonableCostsSetByAgencyCents.getD 0) ∨
    (p ≠ .privateRail ∧ ((mayBillCdtfa x ∧ recoveryRate (debtForFee x) n) ∨
                          (¬mayBillCdtfa x ∧ n = 0)))))

theorem grossRecovery_agrees (p : Account) (x : CostAssessment) (n : Nat) :
    grossRecovery p x = n ↔ lawfulGross p x n := by
  simp only [grossRecovery, lawfulGross, ←demandedCosts_agrees, ← recoveryRate_agrees, ← mayBillCdtfa_agrees]
  grind

structure RecoveryBill where
  assessedCents : Nat
  entitledToRelief : Bool
  relievedCents : Nat
  collectibleCents : Nat
  factsStatementStillRequired : Bool
  interestOnFeeCents : Nat
  collectAndDepositAs : Account
  deriving Repr, ToJson, DecidableEq

def costRecord : String :=
  "Valid demand, due and assessment dates and a reasonable agency collection cost consistent with the fee"

def recoveryRun (p : Account) (x : CostAssessment) : Outcome RecoveryBill :=
  let gross := grossRecovery p x
  let excused := x.agencyFindings.any reasonableFailure
  let fits := p == x.account && x.assessment.year == 2025 && x.due.stamp < x.assessment.stamp &&
    debtForFee x + x.reinstatementAndCollectionCostsCents > 0
  let costs := if p == .privateRail then !demandedCosts x || x.reasonableCostsSetByAgencyCents.isSome
    else x.reasonableCostsSetByAgencyCents.all (fun c => gross ≤ c)
  recordWhen fits (x.assessment.valid && x.due.valid && x.latestEffectiveDemandMailedToObligor.all Date.valid && costs)
    costRecord ⟨gross,excused,if excused then gross else 0,if excused then 0 else gross,
                x.seeksRelief && !x.filedFactsUnderPenaltyOfPerjury,0,p⟩

def recoveryLaw (p : Account) (x : CostAssessment) : Outcome RecoveryBill → Prop :=
  let basis := x.account = p ∧ x.assessment.year = 2025 ∧ x.assessment.stamp > x.due.stamp ∧
    (debtForFee x > 0 ∨ x.reinstatementAndCollectionCostsCents > 0)
  let costs := (p = .privateRail → warningRequired x → x.reasonableCostsSetByAgencyCents ≠ none) ∧
    (p ≠ .privateRail → ∀ c n, x.reasonableCostsSetByAgencyCents = some c → lawfulGross p x n → n ≤ c)
  recordLaw basis (costs ∧ x.assessment.valid ∧ x.due.valid ∧
    ∀ d, x.latestEffectiveDemandMailedToObligor = some d → d.valid) costRecord fun r =>
    lawfulGross p x r.assessedCents ∧
    (r.entitledToRelief ↔ ∃ f, x.agencyFindings = some f ∧ excuses f) ∧
    (r.entitledToRelief → r.collectibleCents = 0) ∧ (¬r.entitledToRelief → r.relievedCents = 0) ∧
    r.collectibleCents + r.relievedCents = r.assessedCents ∧
    (r.factsStatementStillRequired ↔ x.seeksRelief ∧ ¬x.filedFactsUnderPenaltyOfPerjury) ∧
    r.interestOnFeeCents = 0 ∧ r.collectAndDepositAs = p

theorem recovery_agrees (p : Account) (x : CostAssessment) (y : Outcome RecoveryBill) :
    recoveryRun p x = y ↔ recoveryLaw p x y := by
  apply record_agrees
  · simp; grind
  · simp only [← grossRecovery_agrees,←demandedCosts_agrees]
    cases x.latestEffectiveDemandMailedToObligor <;>
      cases x.reasonableCostsSetByAgencyCents <;> simp <;> grind
  · rintro ⟨a,b,c,d,e,f,g⟩
    simp only [RecoveryBill.mk.injEq, ← grossRecovery_agrees, ← reasonableFailure_agrees]
    cases x.agencyFindings <;> simp <;> grind

def balanceExample (p : Account) : CostAssessment :=
  ⟨p,⟨2025,4,2⟩,⟨2024,12,18⟩,some ⟨2025,1,1⟩,true,24900,101,0,0,0,true,.clear,some 19700,
   false,false,none⟩

def costRecovery (p : Account) : Rule :=
  rule (recoveryLaw p) (recoveryRun p) (recovery_agrees p) (balanceExample p)

theorem recovery_day_and_cents :
    let x := balanceExample .sales
    recoveryRun .sales x = .ordinary ⟨19000,false,0,19000,false,0,.sales⟩ ∧
    recoveryRun .sales {x with assessment := ⟨2025,4,1⟩} = .ordinary ⟨0,false,0,0,false,0,.sales⟩ ∧
    recoveryRun .sales {x with unpaidInterestCents := 100} = .ordinary ⟨0,false,0,0,false,0,.sales⟩ ∧
    recoveryRun .privateRail (balanceExample .privateRail) = .ordinary ⟨19700,false,0,19700,false,0,.privateRail⟩ ∧
    recoveryRun .sales {x with agencyFindings := some ⟨true,true,true,false⟩} =
      .ordinary ⟨19000,true,19000,0,false,0,.sales⟩ := by decide +kernel

theorem no_recovery_fee_without_warning :
    recoveryRun .sales {balanceExample .sales with warnedOfCollectionAndRecoveryFee := false} =
      .ordinary ⟨0,false,0,0,false,0,.sales⟩ ∧
    recoveryRun .privateRail {balanceExample .privateRail with
        latestEffectiveDemandMailedToObligor := none, reasonableCostsSetByAgencyCents := none} =
      .ordinary ⟨0,false,0,0,false,0,.privateRail⟩ := by decide +kernel

end TaxLaw.CheckCalifornia
