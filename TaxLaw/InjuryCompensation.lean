import TaxLaw.SourceReading
import TaxLaw.PersonalChecks

namespace TaxLaw.HealthPay
open SourceReading Lean

structure Damages where
  becauseOfPhysicalInjuryOrSickness : Bool
  emotionalDistress : Bool
  medical213ForDistress : Nat
  punitive : Bool
  wrongfulDeath : Bool
  onlyPunitiveUnderLawAtSep131995 : Bool
  filedBeforeStateAllowedNonpunitive : Bool
  deriving Repr, FromJson, ToJson

inductive Injury
  | workersCompensation
  | damages (terms : Damages)
  | accidentOrHealth (untaxedEmployerFundedOrPaid : Nat)
  | serviceDisability (grandfather1975 : Bool) (combatRelated : Nat) (maximumVA : Nat)
  | disabilityFrom692c2
  | public1201
  | stateDependentsLineOfDuty (alsoOwedOutsideDuty : Nat)
  deriving Repr, FromJson, ToJson

def wrongful (d : Damages) :=
  d.wrongfulDeath && d.onlyPunitiveUnderLawAtSep131995 && d.filedBeforeStateAllowedNonpunitive

/-- One separately allocated class of damages. Distress attributable
    to physical injury is represented as physical. Employer amounts
    include applicable previously deductible self-employment payments. -/
def value (gross : Nat) : Injury → Nat
  | .damages d =>
    if d.punitive && !wrongful d then 0
    else if d.becauseOfPhysicalInjuryOrSickness then gross
    else if d.emotionalDistress then min gross d.medical213ForDistress else 0
  | .accidentOrHealth e => gross-e
  | .serviceDisability old combat lower => if old then gross else min gross (max combat lower)
  | .stateDependentsLineOfDuty ordinary => gross-ordinary
  | _ => gross

structure Compensation where
  form : Injury
  amount : Nat
  prior213AllowedRecovery : Nat
  /-- The part attributable to deductions with no tax benefit,
      separately established under §111. -/
  under111 : Nat
  deriving Repr, FromJson, ToJson

def verified (x : Compensation) :=
  x.under111 ≤ x.prior213AllowedRecovery &&
  x.prior213AllowedRecovery ≤ value x.amount x.form && match x.form with
    | .accidentOrHealth n | .serviceDisability _ n _ | .stateDependentsLineOfDuty n => n ≤ x.amount
    | _ => true
def section104 (x : Compensation) := value x.amount x.form - x.prior213AllowedRecovery

theorem no_both_benefits (x : Compensation) (h : verified x = true) :
    section104 x + x.under111 + (x.prior213AllowedRecovery-x.under111) =
      value x.amount x.form := by
  simp only [verified,Bool.and_eq_true,decide_eq_true_eq] at h
  unfold section104; omega

theorem punitive_bar (p : Nat) (d : Damages) (x : d.punitive = true) (y : wrongful d = false) :
    value p (.damages d) = 0 := by simp [value,x,y]

theorem distress_limit (p : Nat) (d : Damages) (x : d.punitive = false)
    (y : d.emotionalDistress = true) (z : d.becauseOfPhysicalInjuryOrSickness = false) :
    value p (.damages d) = min p d.medical213ForDistress := by simp [value,x,y,z]

def injury : Article "US:104" := ⟨direct verified section104⟩

structure Litigation where
  owner : Personal.Input
  item : Compensation
  caPriorMedical : Nat
  caNoBenefit : Nat
  sameCharacterNoWagesFeesNIITInterestAMTOrOtherAdjustments : Bool
  deriving Repr, FromJson, ToJson

structure Award where
  federalTaxable : Nat
  stateTaxable : Nat
  owner : Personal.Output
  deriving Repr, ToJson

def taxable (x : Compensation) := x.amount-section104 x-x.under111

def claimant (x : Litigation) : Except String Award := do
  let r := x.owner
  let h := r.base.household
  let s := r.base.california
  let .damages _ := x.item.form | throw "Only separately allocated damages may enter this return"
  let c := {x.item with prior213AllowedRecovery := x.caPriorMedical,under111 := x.caNoBenefit}
  if !verified x.item || !verified c || !x.sameCharacterNoWagesFeesNIITInterestAMTOrOtherAdjustments ||
      h.otherIncome != 0 || r.child.isSome || Personal.has2555 r || s.residence.source?.isSome ||
      s.adjustments.otherSubtractions + s.adjustments.otherAdditions != 0 then
    throw "Review origin of the claim, allocation of damages, residency, medical benefit and withholding"
  let u := taxable x.item
  let y := taxable c
  let base := {r.base with
    household := {h with otherIncome := u},
    california := {s with adjustments := Personal.supportAdjustment s.adjustments ((y:Int)-u)}}
  return ⟨u,y,← Personal.calculate {r with base}⟩

def settlement (physical : Bool) : Litigation :=
  let d : Damages := ⟨physical,true,2000,false,false,false,false⟩
  ⟨Cases.baseline,⟨.damages d,10000,1000,1000⟩,1000,0,true⟩

end TaxLaw.HealthPay
