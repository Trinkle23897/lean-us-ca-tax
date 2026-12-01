import TaxLaw.StatutoryCheck
import California.Year

namespace TaxLaw.CheckRetirementCare
open Lean StatutoryCheck California

inductive Plan where
  | definedContribution401 | annuity403a | contract403b | deferred457b | ira | other
  deriving DecidableEq, Repr, FromJson, ToJson

inductive Policy where
  | contract7702B | lifeRider101g | separateContract7702B | other
  deriving DecidableEq, Repr, FromJson, ToJson

inductive Insured where
  | employee | spouse | other
  deriving DecidableEq, Repr, FromJson, ToJson

structure Coverage where
  policy : Policy
  meaningfulHomeOrNursingCareAssistance : Bool
  inflationAdjusted : Bool
  consumerProtectionIncludingTermination : Bool
  deriving Repr, FromJson, ToJson

def certified (x : Coverage) :=
  x.policy != .other && x.meaningfulHomeOrNursingCareAssistance &&
    x.inflationAdjusted && x.consumerProtectionIncludingTermination

structure Statement where
  issuerDisclosureForThisProduct : Bool
  issuedOnOwnerRequestAndFiledWithPlan : Bool
  issuerNameAndTIN : Bool
  certification : Bool
  employeeShownAsOwner : Bool
  coveredPersonAndRelationship : Bool
  annualPremiumsOwed : Bool
  otherRequiredInformation : Bool
  deriving Repr, FromJson, ToJson

def filed (s : Statement) :=
  s.issuerDisclosureForThisProduct && s.issuedOnOwnerRequestAndFiledWithPlan &&
    s.issuerNameAndTIN && s.certification && s.employeeShownAsOwner &&
    s.coveredPersonAndRelationship && s.annualPremiumsOwed && s.otherRequiredInformation

structure Distribution where
  day : Date
  plan : Plan
  planOffersThisDistribution : Bool
  coverage : Coverage
  insured : Insured
  jointReturn : Bool
  statement : Statement
  premiumsPaidOrAssessedCents : Nat
  vestedPresentValueCents : Nat
  /-- Annual taxable limit for the employer's plans treated as one
      contract under §402(l)(3)(B), including earlier qualifying draws. -/
  wouldBeTaxableUnder402l3Cents : Nat
  usedPreviouslyThisYearCents : Nat
  grossThisTimeCents : Nat
  deriving Repr, FromJson, ToJson

inductive Provision where
  | trust | annuities | deferred | additionalTax
  deriving DecidableEq

def plans : Provision → List Plan
  | .trust => [.definedContribution401]
  | .annuities => [.annuity403a,.contract403b]
  | .deferred => [.deferred457b]
  | .additionalTax => [.definedContribution401,.annuity403a,.contract403b,.deferred457b]

def entitled (p : Provision) (x : Distribution) : Bool :=
  x.day.stamp > 20251229 && (plans p).contains x.plan && x.planOffersThisDistribution &&
    x.insured != .other && certified x.coverage && filed x.statement

def Eligible (p : Provision) (x : Distribution) : Prop :=
  20251230 ≤ x.day.stamp ∧ x.plan ∈ plans p ∧ x.planOffersThisDistribution ∧
    (x.insured = .employee ∨ x.insured = .spouse) ∧
    x.coverage.policy ∈ [.contract7702B,.lifeRider101g,.separateContract7702B] ∧
    x.coverage.meaningfulHomeOrNursingCareAssistance ∧ x.coverage.inflationAdjusted ∧
    x.coverage.consumerProtectionIncludingTermination ∧
    x.statement.issuerDisclosureForThisProduct ∧ x.statement.issuedOnOwnerRequestAndFiledWithPlan ∧
    x.statement.issuerNameAndTIN ∧ x.statement.certification ∧ x.statement.employeeShownAsOwner ∧
    x.statement.coveredPersonAndRelationship ∧ x.statement.annualPremiumsOwed ∧
    x.statement.otherRequiredInformation

theorem eligibility (p : Provision) (x : Distribution) : entitled p x ↔ Eligible p x := by
  have who (a : Insured) : a ≠ .other ↔ a = .employee ∨ a = .spouse := by cases a <;> simp
  have policies (a : Policy) : a ≠ .other ↔ a ∈ [.contract7702B,.lifeRider101g,.separateContract7702B] :=
    by cases a <;> simp
  simp [Eligible, entitled, certified, filed, who, policies, and_assoc]
  omega

def budget (x : Distribution) :=
  min (min 260000 x.premiumsPaidOrAssessedCents)
      (min x.wouldBeTaxableUnder402l3Cents (x.vestedPresentValueCents / 10))

def WithinLimit (x : Distribution) (cents : Nat) : Prop :=
  cents ≤ x.premiumsPaidOrAssessedCents ∧ 10 * cents ≤ x.vestedPresentValueCents ∧
    cents ≤ 260000 ∧ cents ≤ x.wouldBeTaxableUnder402l3Cents

theorem whole_cent_limit (x : Distribution) (cents : Nat) :
    WithinLimit x cents ↔ cents ≤ budget x := by unfold WithinLimit budget; omega

structure Benefit where
  qualifyingCents : Nat
  exceptedIfSubjectTo72tCents : Nat
  ineligibleRolloverFor401a31_402f_3405Cents : Nat
  deriving DecidableEq, Repr, ToJson

def allowance (x : Distribution) : Benefit :=
  let permitted := min x.grossThisTimeCents (budget x - x.usedPreviouslyThisYearCents)
  let additional := if x.insured == .spouse && !x.jointReturn then 0 else permitted
  ⟨permitted, additional, permitted⟩

def Maximum (x : Distribution) (v : Benefit) : Prop :=
  v.qualifyingCents ≤ x.grossThisTimeCents ∧
  WithinLimit x (v.qualifyingCents + x.usedPreviouslyThisYearCents) ∧
  (v.qualifyingCents = x.grossThisTimeCents ∨
    ¬WithinLimit x (v.qualifyingCents + x.usedPreviouslyThisYearCents + 1)) ∧
  (if x.insured = .spouse ∧ ¬x.jointReturn then v.exceptedIfSubjectTo72tCents = 0
   else v.exceptedIfSubjectTo72tCents = v.qualifyingCents) ∧
  v.ineligibleRolloverFor401a31_402f_3405Cents = v.qualifyingCents

theorem binding_limit (x : Distribution) (v : Benefit) (ok : WithinLimit x x.usedPreviouslyThisYearCents) :
    allowance x = v ↔ Maximum x v := by
  rw [whole_cent_limit] at ok
  cases v
  simp [Maximum,whole_cent_limit,allowance]
  grind

private def missing : Outcome Benefit :=
  .needs "Check the distribution date, aggregate limit and amounts already used this year."

def applyBenefit (p : Provision) (x : Distribution) : Outcome Benefit :=
  if !x.day.valid2025 then missing
  else if !entitled p x then .outside
  else if budget x < x.usedPreviouslyThisYearCents then missing
  else .special (allowance x)

def Law (p : Provision) (x : Distribution) (v : Outcome Benefit) : Prop :=
  (¬x.day.valid2025 ∧ v = missing) ∨ (x.day.valid2025 ∧
    ((¬Eligible p x ∧ v = .outside) ∨ (Eligible p x ∧
      ((¬WithinLimit x x.usedPreviouslyThisYearCents ∧ v = missing) ∨
       (WithinLimit x x.usedPreviouslyThisYearCents ∧ ∃ b, Maximum x b ∧ v = .special b)))))

theorem benefit_agrees (p : Provision) (x : Distribution) (v : Outcome Benefit) :
    applyBenefit p x = v ↔ Law p x v := by
  by_cases ok : WithinLimit x x.usedPreviouslyThisYearCents
  · have h := (whole_cent_limit x _).1 ok
    have fits (b) := binding_limit x b ok
    simp only [Law, ← eligibility, ok, not_true_eq_false, false_and, false_or, true_and, ← fits,
      exists_eq_left']
    unfold applyBenefit
    grind
  · have h : budget x < x.usedPreviouslyThisYearCents := by rw [whole_cent_limit] at ok; omega
    simp [Law,← eligibility,ok,applyBenefit,h]
    grind

def payment (plan : Plan) : Distribution :=
  ⟨⟨2025,12,30⟩,plan,true,⟨.contract7702B,true,true,true⟩,.spouse,true,
    ⟨true,true,true,true,true,true,true,true⟩,390000,3400000,3300000,0,300000⟩

def care (p : Provision) : Rule :=
  let plan := (plans p).headD .other
  rule (Law p) (applyBenefit p) (benefit_agrees p) (payment plan)

theorem two_days_and_two_filing_statuses :
    let joint := payment .definedContribution401
    applyBenefit .additionalTax {joint with day := ⟨2025,12,29⟩} = .outside ∧
    applyBenefit .additionalTax joint = .special ⟨260000,260000,260000⟩ ∧
    applyBenefit .additionalTax {joint with jointReturn := false} = .special ⟨260000,0,260000⟩ := by
  decide +kernel

theorem draws_on_both_december_dates :
    let x := {payment .definedContribution401 with
      premiumsPaidOrAssessedCents := 100000, vestedPresentValueCents := 1000000,
      wouldBeTaxableUnder402l3Cents := 30000, grossThisTimeCents := 10000}
    applyBenefit .trust x = .special ⟨10000,10000,10000⟩ ∧
    applyBenefit .trust {x with
      day := ⟨2025,12,31⟩, usedPreviouslyThisYearCents := 10000, grossThisTimeCents := 20000} =
      .special ⟨20000,20000,20000⟩ := by decide +kernel

end TaxLaw.CheckRetirementCare
