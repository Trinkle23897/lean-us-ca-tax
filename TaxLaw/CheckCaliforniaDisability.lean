import TaxLaw.CheckCaliforniaAgency
import TaxLaw.BusinessDays

namespace TaxLaw.CheckCalifornia
open Lean California StatutoryCheck

/-- Signed calendar days, with January 1, 2025 equal to 1. Both endpoints count. -/
structure PeriodDays where
  start : Int
  last : Option Int
  deriving Repr, ToJson, FromJson

def during (d : Int) (period : PeriodDays) : Bool :=
  period.start ≤ d && !(period.last.any (· < d))

def includesDay (period : PeriodDays) (d : Int) : Prop :=
  (∀ n, period.last = some n → d ≤ n) ∧ d ≥ period.start

theorem includesDay_agrees (period : PeriodDays) (d : Int) :
    during d period = true ↔ includesDay period d := by
  unfold during includesDay
  cases period.last <;> simp; grind

def dayIn2025 (day : Date) : Int := (civilDay day : Int) - civilDay ⟨2024,12,31⟩

def disabilityAct (p : Account) : Date :=
  if p == .sales then ⟨2000,1,1⟩ else if p == .income then ⟨2002,9,23⟩ else ⟨2001,1,1⟩

structure ImpairmentEvidence where
  preventedManagementPeriod : PeriodDays
  medicallyDeterminablePhysicalOrMental : Bool
  terminalOrExpectedToCauseDeath : Bool
  continuousMonthsExpected : Nat
  actualContinuousMonths : Nat
  physicianSignedStatement : Bool
  deriving Repr, ToJson, FromJson

def qualifyingImpairment (p : Account) (d : Int) (e : ImpairmentEvidence) : Bool :=
  during d e.preventedManagementPeriod && e.medicallyDeterminablePhysicalOrMental &&
    (p != .income || e.physicianSignedStatement) &&
    (e.terminalOrExpectedToCauseDeath || e.continuousMonthsExpected ≥ 12 ||
      (p != .income && e.actualContinuousMonths ≥ 12))

def medicalLimit (p : Account) (e : ImpairmentEvidence) (d : Int) : Prop :=
  e.medicallyDeterminablePhysicalOrMental ∧ includesDay e.preventedManagementPeriod d ∧
  (p = .income → e.physicianSignedStatement) ∧
  (e.terminalOrExpectedToCauseDeath ∨ e.continuousMonthsExpected > 11 ∨
    (e.actualContinuousMonths > 11 ∧ p ≠ .income))

theorem medicalLimit_agrees (p : Account) (d : Int) (e : ImpairmentEvidence) :
    qualifyingImpairment p d e = true ↔ medicalLimit p e d := by
  simp [qualifyingImpairment,medicalLimit,includesDay_agrees]; grind

structure IndividualClaimPeriod where
  account : Account
  individual : Bool
  taxUnderPart10 : Bool
  periodSection : String
  claimForRefund : Bool
  examineDay : Int
  lifetime : PeriodDays
  timeBarsJudgmentBarsAndOtherBarsWithoutTolling : List PeriodDays
  spousalAndOtherLegalFinancialAuthority : List PeriodDays
  evidenceFiledWithAgency : Bool
  missingRequiredProofItems : List String
  impairments : List ImpairmentEvidence
  irsDeterminationsFiledWithFTB : List PeriodDays
  deriving Repr, ToJson, FromJson

def proofOfDisability (p : Account) (x : IndividualClaimPeriod) : Bool :=
  x.evidenceFiledWithAgency && x.missingRequiredProofItems.isEmpty &&
  (x.impairments.any (qualifyingImpairment p x.examineDay) ||
    (p == .income && x.irsDeterminationsFiledWithFTB.any (during x.examineDay)))

def medicallyDisabled (p : Account) (x : IndividualClaimPeriod) : Prop :=
  ((p = .income ∧ ∃ federal ∈ x.irsDeterminationsFiledWithFTB, includesDay federal x.examineDay) ∨
    ∃ e ∈ x.impairments, medicalLimit p e x.examineDay) ∧
  x.missingRequiredProofItems = [] ∧ x.evidenceFiledWithAgency

theorem disabilityProof_agrees (p : Account) (x : IndividualClaimPeriod) :
    proofOfDisability p x = true ↔ medicallyDisabled p x := by
  simp [proofOfDisability,medicallyDisabled,medicalLimit_agrees,includesDay_agrees]; grind

structure SuspensionEffect where
  excludedByPriorBar : Bool
  agencyMedicalProofFurnished : Bool
  representativeAuthorizedThatDay : Bool
  suspendIfPeriodOtherwiseRunningThatDay : Bool
  deriving Repr, ToJson, DecidableEq

def suspensionRun (p : Account) (refs : List String) (x : IndividualClaimPeriod) :
    Outcome SuspensionEffect :=
  let here := x.account == p && x.individual && (p != .income || x.taxUnderPart10) &&
    refs.contains x.periodSection && during x.examineDay x.lifetime
  let barred := (p == .income || x.claimForRefund) &&
    x.timeBarsJudgmentBarsAndOtherBarsWithoutTolling.any (during (dayIn2025 (disabilityAct p)))
  let proof := proofOfDisability p x
  let represented := x.spousalAndOtherLegalFinancialAuthority.any (during x.examineDay)
  ordinaryWhen here ⟨barred,proof,represented,proof && !barred && !represented⟩

def suspensionLaw (p : Account) (refs : List String) (x : IndividualClaimPeriod) :
    Outcome SuspensionEffect → Prop :=
  effectLaw (includesDay x.lifetime x.examineDay ∧ x.periodSection ∈ refs ∧
    x.individual ∧ (p = .income → x.taxUnderPart10) ∧ p = x.account) fun r =>
    (r.excludedByPriorBar ↔ (x.claimForRefund ∨ p = .income) ∧
      ∃ b ∈ x.timeBarsJudgmentBarsAndOtherBarsWithoutTolling, includesDay b (dayIn2025 (disabilityAct p))) ∧
    (r.agencyMedicalProofFurnished ↔ medicallyDisabled p x) ∧
    (r.representativeAuthorizedThatDay ↔
      ∃ a ∈ x.spousalAndOtherLegalFinancialAuthority, includesDay a x.examineDay) ∧
    (r.suspendIfPeriodOtherwiseRunningThatDay ↔
      ¬r.representativeAuthorizedThatDay ∧ ¬r.excludedByPriorBar ∧ r.agencyMedicalProofFurnished)

theorem suspension_agrees (p : Account) (refs : List String) (x : IndividualClaimPeriod)
    (y : Outcome SuspensionEffect) : suspensionRun p refs x = y ↔ suspensionLaw p refs x y := by
  apply effect_agrees
  · simp [←includesDay_agrees]; grind
  · rintro ⟨a,b,c,d⟩
    rw [SuspensionEffect.mk.injEq,bool_equivalence _ a,bool_equivalence _ b,
      bool_equivalence _ c,bool_equivalence _ d]
    simp only [←disabilityProof_agrees,←includesDay_agrees,←List.any_eq_true]
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq]
    grind

def claimDuringIllness (p : Account) (s : String) : IndividualClaimPeriod :=
  ⟨p,true,true,s,true,22,⟨-27000,none⟩,[],[⟨23,none⟩],true,[],
   [⟨⟨-4,some 61⟩,true,false,12,2,true⟩],[]⟩

def financialDisability (p : Account) (s : String) (rest : List String) : Rule :=
  let refs := s::rest
  rule (suspensionLaw p refs) (suspensionRun p refs) (suspension_agrees p refs) (claimDuringIllness p s)

theorem authorization_bar_and_actual_duration :
    let x := claimDuringIllness .income "19306"
    let e : ImpairmentEvidence := ⟨⟨0,none⟩,true,false,4,12,true⟩
    suspensionRun .income ["19306"] x = .ordinary ⟨false,true,false,true⟩ ∧
    suspensionRun .income ["19306"] {x with examineDay := 23} = .ordinary ⟨false,true,true,false⟩ ∧
    suspensionRun .income ["19306"] {x with timeBarsJudgmentBarsAndOtherBarsWithoutTolling := [⟨-8135,none⟩]} =
      .ordinary ⟨true,true,false,false⟩ ∧
    qualifyingImpairment .sales 22 e ∧ ¬qualifyingImpairment .income 22 e := by decide +kernel

end TaxLaw.CheckCalifornia
