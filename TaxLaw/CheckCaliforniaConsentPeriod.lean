import TaxLaw.CheckCaliforniaAgency

namespace TaxLaw.CheckCalifornia
open Lean StatutoryCheck

/-- Times are in a common increasing ledger unit. Expiration itself is excluded. -/
inductive WrittenAssent where
  | partyConsent | agreement | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure WrittenExtension where
  form : WrittenAssent
  executedAt : Nat
  agreedExpiry : Nat
  deriving Repr, ToJson, FromJson

def insertExtension (x : WrittenExtension) : List WrittenExtension → List WrittenExtension
  | [] => [x]
  | r::rs => if x.executedAt ≤ r.executedAt then x::r::rs else r::insertExtension x rs

def orderExtensions (xs : List WrittenExtension) := xs.foldr insertExtension []

def replyExtends (initialConsent : Bool) (base current : Nat) (r : WrittenExtension) : Bool :=
  (r.form == .agreement || (initialConsent && r.executedAt < base && r.form == .partyConsent)) &&
  r.executedAt < current && current < r.agreedExpiry

def timelyConsent (initialConsent : Bool) (base current : Nat) (r : WrittenExtension) : Prop :=
  current < r.agreedExpiry ∧ r.executedAt < current ∧
    (r.form = .agreement ∨ (r.form = .partyConsent ∧ r.executedAt < base ∧ initialConsent))

theorem replyExtends_agrees (b : Bool) (base current : Nat) (r : WrittenExtension) :
    replyExtends b base current r = true ↔ timelyConsent b base current r := by
  simp [replyExtends,timelyConsent]
  grind

def consentExpiry (b : Bool) (base current : Nat) : List WrittenExtension → Nat
  | [] => current
  | r :: rest =>
    consentExpiry b base (if replyExtends b base current r then r.agreedExpiry else current) rest

def agreementHistory (b : Bool) (base current : Nat) : List WrittenExtension → Nat → Prop
  | [], endAt => endAt = current
  | r :: rest, endAt =>
    (timelyConsent b base current r ∧ agreementHistory b base r.agreedExpiry rest endAt) ∨
    (¬timelyConsent b base current r ∧ agreementHistory b base current rest endAt)

theorem consentExpiry_agrees (b : Bool) (base current : Nat) (rs : List WrittenExtension) (endAt : Nat) :
    consentExpiry b base current rs = endAt ↔ agreementHistory b base current rs endAt := by
  induction rs generalizing current with
  | nil => simp [consentExpiry,agreementHistory,eq_comm]
  | cons a xs ih =>
    simp only [consentExpiry,agreementHistory,←replyExtends_agrees,←ih]
    cases replyExtends b base current a <;> simp

inductive ExtendedProcedure where
  | deficiencyNoticeService | insuranceAssessmentNotice | ftbAssessmentAfterNpaMailingPeriod
  | stateBoardEscapeAssessment | other
  deriving Repr, DecidableEq, ToJson, FromJson

def extendedAct : Account → ExtendedProcedure
  | .insurance => .insuranceAssessmentNotice
  | .income => .ftbAssessmentAfterNpaMailingPeriod
  | .stateProperty => .stateBoardEscapeAssessment
  | _ => .deficiencyNoticeService

structure AssessmentPeriod where
  account : Account
  action : ExtendedProcedure
  insurerOrSurplusLineBroker : Bool
  normalExpiry : Nat
  consentsForThisTaxpayerAndPeriod : List WrittenExtension
  actionAt : Nat
  consentRequestYear : Option Nat
  deriving Repr, ToJson, FromJson

structure ExtendedAssessment where
  finalExpiry : Nat
  actionWithinAddedPeriod : Bool
  mustAdviseRightToRefuseOrLimitToParticularTime : Bool
  deriving Repr, DecidableEq, ToJson

def extendsRun (p : Account) (x : AssessmentPeriod) : Outcome ExtendedAssessment :=
  let first := x.normalExpiry
  let last := consentExpiry true first first (orderExtensions x.consentsForThisTaxpayerAndPeriod)
  ordinaryWhen (x.account == p && x.action == extendedAct p && (p != .insurance || x.insurerOrSurplusLineBroker))
    ⟨last,first ≤ x.actionAt && x.actionAt < last, p == .income && x.consentRequestYear.any (· ≥ 2001)⟩

def extendsLaw (p : Account) (x : AssessmentPeriod) : Outcome ExtendedAssessment → Prop :=
  effectLaw (extendedAct p = x.action ∧ p = x.account ∧ (p = .insurance → x.insurerOrSurplusLineBroker)) fun e =>
    agreementHistory true x.normalExpiry x.normalExpiry (orderExtensions x.consentsForThisTaxpayerAndPeriod) e.finalExpiry ∧
    (e.actionWithinAddedPeriod ↔ x.actionAt < e.finalExpiry ∧ ¬x.actionAt < x.normalExpiry) ∧
    (e.mustAdviseRightToRefuseOrLimitToParticularTime ↔ ∃ yr, x.consentRequestYear = some yr ∧ yr > 2000 ∧ p = .income)

theorem extends_agrees (p : Account) (x : AssessmentPeriod) (y : Outcome ExtendedAssessment) :
    extendsRun p x = y ↔ extendsLaw p x y := by
  unfold extendsRun extendsLaw
  simp only []
  apply effect_agrees
  · simp; grind
  · rintro ⟨t,a,b⟩
    rw [ExtendedAssessment.mk.injEq,bool_equivalence _ a,bool_equivalence _ b]
    cases x.consentRequestYear <;> simp [←consentExpiry_agrees] <;> grind

def extendAssessment (p : Account) : Rule :=
  rule (extendsLaw p) (extendsRun p) (extends_agrees p)
    ⟨p,extendedAct p,p == .insurance,100,[⟨.partyConsent,99,160⟩,⟨.agreement,159,200⟩],199,some 2025⟩

theorem timely_renewal_not_lapse :
    consentExpiry true 100 100 [⟨.partyConsent,99,160⟩,⟨.agreement,160,200⟩] = 160 ∧
    consentExpiry true 100 100 [⟨.partyConsent,99,160⟩,⟨.agreement,159,200⟩] = 200 ∧
    consentExpiry false 100 100 [⟨.partyConsent,99,160⟩] = 100 := by decide +kernel

theorem reorder_real_assent :
    extendsRun .income ⟨.income,.ftbAssessmentAfterNpaMailingPeriod,false,100,
      [⟨.agreement,159,200⟩,⟨.partyConsent,99,160⟩],200,some 2001⟩ = .ordinary ⟨200,false,true⟩ := by
  decide +kernel

theorem parallel_consents_before_original_expiry :
    consentExpiry true 100 100 [⟨.partyConsent,90,120⟩,⟨.partyConsent,95,150⟩] = 150 ∧
    consentExpiry true 100 100 [⟨.partyConsent,90,120⟩,⟨.partyConsent,100,150⟩] = 120 := by decide +kernel

end TaxLaw.CheckCalifornia
