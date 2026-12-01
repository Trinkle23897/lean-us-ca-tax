import TaxLaw.CheckCaliforniaDeficiencyService

namespace TaxLaw.CheckCalifornia
open Lean California StatutoryCheck

inductive UseTaxForm where
  | article18501 | article18601 | section18633 | section18633_5 | article23771 | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure UseReturn where
  form : UseTaxForm
  yearBegan : Date
  yearEnded : Date
  purchasedOn : Date
  original : Bool
  sellerPermitOrPart1RegistrationRequired : Bool
  reportedQualifiedUseTaxCents : Option Nat
  marriedSeparatePersonalReturns : Bool
  otherSpouseReportedCents : Option Nat
  assessableQualifiedUseDeficiencyCents : Nat
  filed : Date
  lastDayDue : Date
  lastDayTimelyIfExtended : Date
  fraudOrIntentToAvoidPartOrAuthorizedRules : Bool
  deriving Repr, ToJson, FromJson

def qualifiedReturn (x : UseReturn) : Bool :=
  x.form != .other && x.original && !x.sellerPermitOrPart1RegistrationRequired &&
    x.filed.stamp ≤ x.lastDayTimelyIfExtended.stamp &&
    x.yearBegan.year ≥ 2010 && x.purchasedOn.year ≥ 2010 &&
    x.reportedQualifiedUseTaxCents.isSome && x.assessableQualifiedUseDeficiencyCents > 0

def eligibleOriginal (x : UseReturn) : Prop :=
  x.original ∧ x.form ≠ .other ∧ x.filed.stamp ≤ x.lastDayTimelyIfExtended.stamp ∧
  x.reportedQualifiedUseTaxCents.isSome ∧ x.sellerPermitOrPart1RegistrationRequired = false ∧
  0 < x.assessableQualifiedUseDeficiencyCents ∧ 2010 ≤ x.purchasedOn.year ∧ 2010 ≤ x.yearBegan.year

theorem qualifiedReturn_agrees (x : UseReturn) : qualifiedReturn x = true ↔ eligibleOriginal x := by
  simp [qualifiedReturn,eligibleOriginal]; grind

def reportedUseTotal (x : UseReturn) :=
  x.reportedQualifiedUseTaxCents.getD 0 +
    (if x.marriedSeparatePersonalReturns then x.otherSpouseReportedCents.getD 0 else 0)

def sixYears (x : UseReturn) :=
  decide (x.assessableQualifiedUseDeficiencyCents * 4 > reportedUseTotal x)

def grossUnderstatement (x : UseReturn) : Prop :=
  let reported := x.reportedQualifiedUseTaxCents.getD 0
  (x.marriedSeparatePersonalReturns ∧
    100 * x.assessableQualifiedUseDeficiencyCents > 25 * (x.otherSpouseReportedCents.getD 0 + reported)) ∨
  (¬x.marriedSeparatePersonalReturns ∧ 100 * x.assessableQualifiedUseDeficiencyCents > 25 * reported)

theorem sixYears_agrees (x : UseReturn) : sixYears x = true ↔ grossUnderstatement x := by
  unfold sixYears grossUnderstatement reportedUseTotal
  cases x.marriedSeparatePersonalReturns <;> simp <;> omega

structure QualifiedWindow where
  exceedsOneQuarter : Bool
  statutoryNoticeAnniversary : Date
  subjectToProvenFraudOrEvasionException : Bool
  deriving Repr, DecidableEq, ToJson

def specialUseWindow (x : UseReturn) : QualifiedWindow :=
  let anchor := Procedure.later x.filed (some x.lastDayDue)
  ⟨sixYears x,Procedure.months anchor (if sixYears x then 72 else 36),
   x.fraudOrIntentToAvoidPartOrAuthorizedRules⟩

def qualifiedAnniversary (x : UseReturn) (w : QualifiedWindow) : Prop :=
  (w.exceedsOneQuarter = true ↔ grossUnderstatement x) ∧
  (∃ base, laterTerm x.filed x.lastDayDue base ∧
    ((grossUnderstatement x ∧ w.statutoryNoticeAnniversary = Procedure.months base (6*12)) ∨
    (¬grossUnderstatement x ∧ w.statutoryNoticeAnniversary = Procedure.months base (3*12)))) ∧
  w.subjectToProvenFraudOrEvasionException = x.fraudOrIntentToAvoidPartOrAuthorizedRules

theorem specialUseWindow_agrees (x : UseReturn) (w : QualifiedWindow) :
    specialUseWindow x = w ↔ qualifiedAnniversary x w := by
  cases w
  unfold specialUseWindow qualifiedAnniversary
  simp only [←laterTerm_agrees,←sixYears_agrees]
  cases sixYears x <;> simp <;> grind

def useEvidence (x : UseReturn) :=
  x.yearBegan.valid && x.yearEnded.valid && x.purchasedOn.valid && x.filed.valid &&
    x.lastDayDue.valid && x.lastDayTimelyIfExtended.valid &&
    x.lastDayDue.stamp ≤ x.lastDayTimelyIfExtended.stamp &&
    x.yearBegan.stamp ≤ x.purchasedOn.stamp && x.purchasedOn.stamp ≤ x.yearEnded.stamp &&
    x.yearEnded.stamp ≤ x.filed.stamp &&
    (!x.marriedSeparatePersonalReturns || x.otherSpouseReportedCents.isSome)

def useMissing := "Check filing and purchase dates, and the other spouse's use-tax amount on separate returns."

def qualifiedUseRun (x : UseReturn) : Outcome QualifiedWindow :=
  if !useEvidence x then .needs useMissing
  else ordinaryWhen (qualifiedReturn x) (specialUseWindow x)

def qualifiedUseLaw (x : UseReturn) (y : Outcome QualifiedWindow) : Prop :=
  (¬useEvidence x ∧ y = .needs useMissing) ∨
  (useEvidence x ∧ effectLaw (eligibleOriginal x) (qualifiedAnniversary x) y)

theorem qualifiedUse_agrees (x : UseReturn) (y : Outcome QualifiedWindow) :
    qualifiedUseRun x = y ↔ qualifiedUseLaw x y := by
  cases h : useEvidence x
  · simp [qualifiedUseRun,qualifiedUseLaw,h]; exact eq_comm
  · simp [qualifiedUseRun,qualifiedUseLaw,h]
    exact effect_agrees (qualifiedReturn_agrees x) (specialUseWindow_agrees x) y

def electUseTax : UseReturn :=
  ⟨.article18501,⟨2025,1,1⟩,⟨2025,12,31⟩,⟨2025,8,1⟩,true,false,some 8000,true,some 12000,5000,
    ⟨2026,3,1⟩,⟨2026,4,15⟩,⟨2026,10,15⟩,false⟩

def qualifiedUsePeriod : Rule :=
  rule qualifiedUseLaw qualifiedUseRun qualifiedUse_agrees electUseTax

theorem married_qualified_use_threshold_is_strict :
    qualifiedUseRun electUseTax = .ordinary ⟨false,⟨2029,4,15⟩,false⟩ ∧
    qualifiedUseRun {electUseTax with assessableQualifiedUseDeficiencyCents := 5001} =
      .ordinary ⟨true,⟨2032,4,15⟩,false⟩ ∧
    qualifiedUseRun {electUseTax with otherSpouseReportedCents := none} = .needs useMissing ∧
    qualifiedUseRun {electUseTax with original := false} = .outside := by decide +kernel

end TaxLaw.CheckCalifornia
