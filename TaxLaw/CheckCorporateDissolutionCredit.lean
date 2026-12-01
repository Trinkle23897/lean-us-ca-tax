import TaxLaw.CheckCorporateCaliforniaCharge

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

open California (Date)

/-- One distinct historic assessment. "First" is tested against all
    earlier periods, including short periods and transferred business. -/
structure RepeatedBase where
  monthsOfBusiness : Nat
  baseIncludedInLaterTax : Bool
  deriving Repr, ToJson, FromJson

structure LegacyPayment where
  assessmentId : Nat
  firstInState : Date
  firstTaxAssessedUnder23222Through23224OrPredecessor : Bool
  claimedTaxAssessedUnder23222Through23224OrPredecessor : Bool
  earlierPeriods : List RepeatedBase
  claimedPeriod : RepeatedBase
  paid : Nat
  minimum : Nat
  allowed23201 : Nat
  allowed23202 : Nat
  allowedWhenBusinessCeased : Nat
  taxpayerFiledEvidence : Bool
  ftbSatisfiedWithProofOfAmountPaid : Bool
  deriving Repr, ToJson, FromJson

def fullBase (p : RepeatedBase) := p.monthsOfBusiness == 12 && p.baseIncludedInLaterTax

def supportedBase (transfer : Bool) (p : LegacyPayment) :=
  let underOldLaw := if transfer then p.claimedTaxAssessedUnder23222Through23224OrPredecessor
    else p.firstTaxAssessedUnder23222Through23224OrPredecessor
  p.firstInState.stamp < 19720101 && underOldLaw &&
  !p.earlierPeriods.any fullBase &&
  fullBase p.claimedPeriod && p.taxpayerFiledEvidence && p.ftbSatisfiedWithProofOfAmountPaid

def FirstPaidBase (transfer : Bool) (p : LegacyPayment) :=
  p.taxpayerFiledEvidence ∧ p.ftbSatisfiedWithProofOfAmountPaid ∧
  p.claimedPeriod.monthsOfBusiness = 12 ∧ p.claimedPeriod.baseIncludedInLaterTax ∧
  (transfer → p.claimedTaxAssessedUnder23222Through23224OrPredecessor) ∧
  (¬transfer → p.firstTaxAssessedUnder23222Through23224OrPredecessor) ∧ p.firstInState.stamp < 19720101 ∧
  ∀ q ∈ p.earlierPeriods, q.monthsOfBusiness = 12 → ¬q.baseIncludedInLaterTax

theorem proof_of_first_period (transfer : Bool) (p : LegacyPayment) :
    supportedBase transfer p ↔ FirstPaidBase transfer p := by
  cases transfer <;> simp [supportedBase,fullBase,FirstPaidBase] <;> grind

def unusedExcess (transfer : Bool) (p : LegacyPayment) :=
  if supportedBase transfer p then p.paid - p.minimum - p.allowed23201 - p.allowedWhenBusinessCeased -
    (if transfer then p.allowed23202 else 0) else 0

def FirstCredit (transfer : Bool) (p : LegacyPayment) (credit : Nat) :=
  let used := p.minimum + p.allowedWhenBusinessCeased + p.allowed23201 +
    (if transfer then p.allowed23202 else 0)
  (FirstPaidBase transfer p ∧ credit + used = max used p.paid) ∨
  (¬FirstPaidBase transfer p ∧ credit = 0)

theorem no_double_credit (t : Bool) (p : LegacyPayment) (c : Nat) :
    unusedExcess t p = c ↔ FirstCredit t p c := by
  simp only [FirstCredit,←proof_of_first_period,unusedExcess]
  grind

def AdditionalCredit : List LegacyPayment → Nat → Prop
  | [], n => n = 0
  | p :: rest, n => ∃ c r, FirstCredit true p c ∧ AdditionalCredit rest r ∧ n = c + r

theorem transferor_balance (xs : List LegacyPayment) (n : Nat) :
    (xs.map (unusedExcess true)).sum = n ↔ AdditionalCredit xs n := by
  induction xs generalizing n with
  | nil => simp [AdditionalCredit,eq_comm]
  | cons h t ih => simp [AdditionalCredit,←no_double_credit,←ih,eq_comm]

/-- Each spell is maximal. Reinstatement ends the suspension at the
    start of the recorded day. An open spell runs to the award date. -/
structure SuspensionSpell where
  since : Date
  restored : Option Date
  deriving Repr, ToJson, FromJson

def suspensionStart (p : SuspensionSpell) : Date :=
  if p.since.stamp < 19750101 then ⟨1975,1,1⟩ else p.since

def fourYears (award : Date) (p : SuspensionSpell) : Bool :=
  (Procedure.months (suspensionStart p) 48).stamp ≤ min award.stamp (p.restored.getD award).stamp

def SuspendedFourYears (award : Date) (p : SuspensionSpell) :=
  let anniversary := (Procedure.months (suspensionStart p) (4*12)).stamp
  anniversary ≤ award.stamp ∧ ∀ d, p.restored = some d → anniversary ≤ d.stamp

theorem four_continuous_years (a : Date) (p : SuspensionSpell) :
    fourYears a p ↔ SuspendedFourYears a p := by
  cases h : p.restored <;> simp [fourYears,SuspendedFourYears,h]
  omega

structure ExitCredits where
  year : Dates
  closing : EnterpriseLaw.Delivered
  lastReturnDay : Date
  alternativeLimit : Option Date
  claimFiled : Option Date
  grant : Date
  otherwiseOutstandingCents : Nat
  suspensions : List SuspensionSpell
  own : LegacyPayment
  acquiredInReorganization23251To54OrPredecessor : Bool
  priorTransferorsIncludingSelfInThatCapacity : List LegacyPayment
  deriving Repr, ToJson, FromJson

def exitCreditDates (x : ExitCredits) :=
  x.year.ordered && EnterpriseLaw.datesOrdered x.closing && x.lastReturnDay.valid &&
  x.alternativeLimit.all Date.valid && x.grant.valid && x.claimFiled.all Date.valid &&
  x.suspensions.all (fun s => s.since.valid && s.restored.all (fun d => d.valid && s.since.stamp ≤ d.stamp)) &&
  (x.own :: x.priorTransferorsIncludingSelfInThatCapacity).all (fun p => p.firstInState.valid) &&
  decide ((x.own :: x.priorTransferorsIncludingSelfInThatCapacity).map (·.assessmentId)).Nodup

def finalLimit (x : ExitCredits) :=
  max (Procedure.months x.lastReturnDay 48).stamp ((x.alternativeLimit.map Date.stamp).getD 0)

def timelyEnding (x : ExitCredits) :=
  (EnterpriseLaw.formalEnd x.closing).any (fun d => x.year.contains d && d.stamp ≤ x.grant.stamp) &&
  (x.grant.stamp ≤ finalLimit x || x.claimFiled.any (fun d => d.stamp ≤ finalLimit x)) &&
  !x.suspensions.any (fourYears x.grant)

def InCreditTime (x : ExitCredits) :=
  (∃ d, EnterpriseLaw.EndsOn x.closing d ∧ d.stamp ≤ x.grant.stamp ∧ x.year.contains d) ∧
  (∀ s ∈ x.suspensions, ¬SuspendedFourYears x.grant s) ∧
  (x.grant.stamp ≤ finalLimit x ∨ ∃ d, x.claimFiled = some d ∧ d.stamp ≤ finalLimit x)

theorem eligible_exit (x : ExitCredits) : timelyEnding x ↔ InCreditTime x := by
  simp [timelyEnding,InCreditTime,any_witness,EnterpriseLaw.filing_not_delivery,←four_continuous_years]
  grind

structure ExitAllowance where
  claimLimit : Nat
  own : Nat
  transferred : Nat
  refundableCreditCents : Nat
  excessOverOutstandingLiability : Nat
  deriving Repr,ToJson,DecidableEq

def exitAmounts (x : ExitCredits) : ExitAllowance :=
  let self := unusedExcess false x.own
  let t := if x.acquiredInReorganization23251To54OrPredecessor then
    (x.priorTransferorsIncludingSelfInThatCapacity.map (unusedExcess true)).sum else 0
  ⟨finalLimit x,self,t,self+t,self+t-x.otherwiseOutstandingCents⟩

def BothCredits (x : ExitCredits) (e : ExitAllowance) :=
  e.claimLimit = finalLimit x ∧ FirstCredit false x.own e.own ∧
  ((x.acquiredInReorganization23251To54OrPredecessor ∧
     AdditionalCredit x.priorTransferorsIncludingSelfInThatCapacity e.transferred) ∨
   (¬x.acquiredInReorganization23251To54OrPredecessor ∧ e.transferred = 0)) ∧
  e.own + e.transferred = e.refundableCreditCents ∧
  e.excessOverOutstandingLiability + min x.otherwiseOutstandingCents e.refundableCreditCents = e.refundableCreditCents

theorem credits_are_additive (x : ExitCredits) (e : ExitAllowance) :
    exitAmounts x = e ↔ BothCredits x e := by
  cases e
  simp [BothCredits,exitAmounts,←no_double_credit,←transferor_balance]
  grind

def exitGap := "需正确的批准、退出、暂停日期和不重复的历史评税记录"

def creditAtExit (x : ExitCredits) :=
  requireFacts (exitCreditDates x) exitGap
    (assess (timelyEnding x) x.acquiredInReorganization23251To54OrPredecessor (exitAmounts x))

def AllowedAtExit (x : ExitCredits) (y : Outcome ExitAllowance) :=
  Supported (exitCreditDates x) exitGap
   (Determination (InCreditTime x) x.acquiredInReorganization23251To54OrPredecessor (BothCredits x) y) y

theorem dissolution_credit (x : ExitCredits) (y : Outcome ExitAllowance) :
    creditAtExit x = y ↔ AllowedAtExit x y :=
  supported Iff.rfl (determines (eligible_exit x) Iff.rfl (credits_are_additive x) y)

def oldExcess : LegacyPayment := ⟨81,⟨1965,7,1⟩,true,true,[⟨6,true⟩],⟨12,true⟩,270000,10000,0,0,0,true,true⟩
def exitCase : ExitCredits :=
  ⟨calendar,⟨.foreignWithdrawal,⟨2025,11,22⟩,some ⟨2025,12,1⟩⟩,⟨2026,4,15⟩,none,
   some ⟨2030,4,15⟩,⟨2030,6,2⟩,80000,[],oldExcess,true,[{oldExcess with assessmentId := 72,allowed23202 := 190000}]⟩

def exitRule := rule AllowedAtExit creditAtExit dissolution_credit exitCase

theorem exit_claim_preserved :
    creditAtExit exitCase = .special ⟨20300415,260000,70000,330000,250000⟩ ∧
    creditAtExit {exitCase with claimFiled := some ⟨2030,4,16⟩} = .outside ∧
    creditAtExit {exitCase with suspensions := [⟨⟨1975,1,1⟩,some ⟨1979,1,1⟩⟩]} = .outside := by
  decide +kernel
theorem transferred_full_year_follows_unqualified_start :
    let t := {oldExcess with firstTaxAssessedUnder23222Through23224OrPredecessor := false, allowed23202 := 190000}
    unusedExcess true t = 70000 ∧ unusedExcess false t = 0 ∧
      unusedExcess true {t with claimedTaxAssessedUnder23222Through23224OrPredecessor := false} = 0 := by decide +kernel

end TaxLaw.CheckCorporate
