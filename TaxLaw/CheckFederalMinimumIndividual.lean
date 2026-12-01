import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalMinimumReturn

namespace TaxLaw.CheckFederalMinimumIndividual
open Lean StatutoryCheck

open CheckFederalMinimumReturn (Basis Facts valid months)
open CheckFederalMinimumBasis (Exposure schedule)
open CheckFederalMinimumRates (Charge)
open CheckFederalMinimumCredits (Comparison)

structure Assessment where
  startingIncomeAfterAdjustments : Int
  exposure : Exposure
  rates : Charge
  tax : Comparison
  deriving Repr, DecidableEq, ToJson

def foreignRecord := "核对 §904(j) 选择、合格被动收入、付款凭证及金额，或用 AMT Form 1116 重算。"
def accountRecord := "核对 §2 身份、§63 扣除和 Schedule A 税额。变更会计年度须填入 §443(b) 常规税额和档位。"
def detailsRecord := "核对 §443(d) 的月数、Form 2555 的个人身份及 ISO 股数。"

def compute (b : Basis) (q : Facts) : Outcome Assessment :=
  let a := q.details
  let count := months a
  let s := schedule b.owner
  let regular := CheckFederalMinimumReturn.beforeAveraging b a q.regularGains
  let raw := CheckFederalMinimumReturn.prior b a
  let value := CheckFederalMinimumReturn.annual raw count
  let basis := CheckFederalMinimumBasis.exposure s b.esbtS value a.remicFloorDollars
  let rate := CheckFederalMinimumRates.beforeCredit s regular.2 basis.taxableExcess4
    (CheckFederalMinimumReturn.minimumStack a) (a.alternativeGains.getD q.regularGains)
  let before := (rate.beforeForeignCredit400+200)/400
  match CheckFederalMinimumCredits.credit s basis rate a.regular.foreign27 before a.foreign with
  | none => .needs foreignRecord
  | some credit =>
    let other := CheckFederalMinimumCredits.comparable a.regular regular.1
    .ordinary ⟨raw,basis,rate,CheckFederalMinimumCredits.impose before credit other 0 count⟩

def required (b : Basis) (q : Facts) (y : Outcome Assessment) : Prop :=
  let d := q.details
  let raw := CheckFederalMinimumReturn.calculated b d
  let s := schedule b.owner
  let reg := CheckFederalMinimumReturn.ordinaryAndOccupied b d q.regularGains
  let basis := CheckFederalMinimumBasis.statutory s b.esbtS
    (CheckFederalMinimumReturn.annual raw (months d)) d.remicFloorDollars
  let rate := CheckFederalMinimumRates.tentative s reg.2 basis.taxableExcess4
    (CheckFederalMinimumReturn.minimumStack d) (d.alternativeGains.getD q.regularGains)
  let total := (rate.beforeForeignCredit400+200)/400
  let ftc := CheckFederalMinimumCredits.creditAllowed s basis rate d.regular.foreign27 total d.foreign
  (ftc = none ∧ y = .needs foreignRecord) ∨
    ∃ amount, ftc = some amount ∧
      y = .ordinary ⟨raw,basis,rate,CheckFederalMinimumCredits.charged total amount
        (CheckFederalMinimumCredits.withoutIncreases d.regular reg.1) 0 (months d)⟩

theorem personal_liability (b : Basis) (q : Facts) (y : Outcome Assessment) :
    compute b q = y ↔ required b q y := by
  simp only [compute,required,CheckFederalMinimumReturn.ordinary_comparison,
    CheckFederalMinimumReturn.before_exemption,CheckFederalMinimumBasis.exempt_exact,
    CheckFederalMinimumRates.minimum_with_foreign_stacking,CheckFederalMinimumCredits.distinct_foreign_credits,
    CheckFederalMinimumCredits.unaveraged_tax,CheckFederalMinimumCredits.additional_only]
  split <;> grind

def run (q : Facts) : Outcome Assessment :=
  match CheckFederalMinimumReturn.basis q.source with
  | none => .needs accountRecord
  | some b => if valid b q.details then compute b q else .needs detailsRecord

def law (q : Facts) (y : Outcome Assessment) : Prop :=
  let source := CheckFederalMinimumReturn.fromLaw q.source
  (source = none ∧ y = .needs accountRecord) ∨
    ∃ b, source = some b ∧
      ((valid b q.details ∧ required b q y) ∨ (valid b q.details = false ∧ y = .needs detailsRecord))

theorem agrees (q : Facts) (y : Outcome Assessment) : run q = y ↔ law q y := by
  simp only [run,law,←personal_liability,← CheckFederalMinimumReturn.deduction_and_status]
  cases CheckFederalMinimumReturn.basis q.source <;> simp <;> grind

def tax (q : Facts) : Option Comparison :=
  match run q with
  | .ordinary a => some a.tax
  | _ => none

def engineer : CheckFederalStandard.Return :=
  let household := { CheckFederalSenior.couple.household with unionAtMeasurement := .noMarriage }
  let profile := { CheckFederalSenior.couple with
    household, filing := .single, spouse := none,
    taxpayer := ⟨⟨2051,1,30⟩,.citizenSSNByDeadline,false⟩ }
  { CheckFederalStandard.disaster with
    persons := profile, income := ⟨20000000,0,0,0,0⟩,
    earnedIncludingTaxableScholarshipsCents := 20000000,
    deductions := ⟨0,0,0,0,0,0⟩ }

def exercise : Facts :=
  ⟨.household engineer 0,{}, {optionExercises := [⟨5000,0,12000,2000⟩]}⟩

theorem held_iso_on_6251 :
    tax exercise = some ⟨171706,0,171706,37067,134639⟩ ∧
    tax {exercise with details := {}} = some ⟨29094,0,29094,37067,0⟩ ∧
    tax {exercise with details := {exercise.details with
      foreign := .form1116Line35 1500,regular := {foreign27 := 1000}}} =
        some ⟨171706,1500,170206,36067,134139⟩ := by decide +kernel

-- §55(b)(1)(D) reaches a person subject to regular tax even
-- when regular taxable income is negative or the tax itself is zero.
theorem no_positive_regular_tax_needed :
    tax ⟨.reported63 (.individual .single false) (-5000),{}, {otherPreferences57 := [100000]}⟩ =
      some ⟨1794,0,1794,0,1794⟩ ∧
    run {exercise with details := {months443d := some 0}} = .needs detailsRecord := by decide +kernel

end TaxLaw.CheckFederalMinimumIndividual
