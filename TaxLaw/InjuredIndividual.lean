import TaxLaw.CarryBenefit
namespace TaxLaw.ProtectedLaw
open Lean
open HealthPay
-- §104(c) archaic punitive-only wrongful death exception.
-- Distress caused by the physical condition is included in
-- the physical class. Standalone distress has a medical cap.
def HarmAmount (g : Nat) (p : Injury) (v : Nat) : Prop :=
 match p with
 | .workersCompensation | .disabilityFrom692c2 | .public1201 => v=g
 | .accidentOrHealth n | .stateDependentsLineOfDuty n => v+min n g=g
 | .serviceDisability grandfather combat va =>
   if grandfather then v=g else v=min (max va combat) g
 | .damages d =>
   if ¬d.punitive ∨ (d.wrongfulDeath ∧ d.onlyPunitiveUnderLawAtSep131995 ∧ d.filedBeforeStateAllowedNonpunitive)
     then if d.becauseOfPhysicalInjuryOrSickness then v=g
          else if d.emotionalDistress then v=min d.medical213ForDistress g else v=0
   else v=0
theorem channel_and_caps (g : Nat) (p : Injury) (v : Nat) :
 HealthPay.value g p=v ↔ HarmAmount g p v := by
 cases p <;> simp [HealthPay.value,HarmAmount,wrongful] <;> grind

def recovery104 (x : Compensation) :=
 if verified x then some (section104 x,x.under111,taxable x) else none
theorem recovered_expense (x : Compensation) (v : Nat × Nat × Nat) :
 recovery104 x=some v ↔ verified x ∧
 HarmAmount x.amount x.form (v.1+x.prior213AllowedRecovery) ∧
 v.2.1=x.under111 ∧ v.1+v.2.1+v.2.2=x.amount := by
 have b : HealthPay.value x.amount x.form ≤ x.amount := by cases x.form <;> simp [HealthPay.value] <;> grind
 have d : verified x → x.under111≤x.prior213AllowedRecovery ∧ x.prior213AllowedRecovery≤HealthPay.value x.amount x.form := by
    simp [verified];grind
 rcases v with ⟨a,b,c⟩
 simp [recovery104,section104,taxable,←channel_and_caps];grind

-- P.L. 104-188 §1605(d). For payments after its enactment
-- made under binding agreements effective on the cutoff,
-- or qualifying decrees/awards issued then or earlier.
def appliesPhysical (bindingAtCutoffOrIssuedThenAndDate : Bool × California.Date) :=
 if !bindingAtCutoffOrIssuedThenAndDate.2.valid then none else
 some (!(bindingAtCutoffOrIssuedThenAndDate.1 && bindingAtCutoffOrIssuedThenAndDate.2.stamp≤19950913))
theorem saved_agreements (p : Bool × California.Date) (v : Bool) :
 appliesPhysical p=some v ↔ p.2.valid ∧ (v=false ↔ p.1 ∧ p.2.stamp≤19950913) := by
 simp [appliesPhysical];grind

inductive Combat
 | directlyArmedConflict | extrahazardous | simulatedWar | instrumentality | other
 deriving DecidableEq,Repr,ToJson,FromJson
structure Allowance104 where
  within104a4AndNot10usc1403 : Bool
  entitledBySeptember241975OrMemberReserveOrWrittenBindingOnThatDay : Bool
  received : Nat
  injury : Combat
  attributableToThatInjury : Nat
  maximumVAIfAppliedThisPeriod : Nat
  deriving Repr,ToJson,FromJson
def serviceAmount (x : Allowance104) :=
 if !x.within104a4AndNot10usc1403 || x.attributableToThatInjury>x.received then none
 else
 let combat:=if x.injury == .other then 0 else x.attributableToThatInjury
 some (HealthPay.value x.received (.serviceDisability
     x.entitledBySeptember241975OrMemberReserveOrWrittenBindingOnThatDay combat x.maximumVAIfAppliedThisPeriod))
theorem service_veterans_minimum (x : Allowance104) (v : Nat) :
 serviceAmount x=some v ↔ x.within104a4AndNot10usc1403 ∧ x.attributableToThatInjury≤x.received ∧
 (if x.entitledBySeptember241975OrMemberReserveOrWrittenBindingOnThatDay then v=x.received
  else v=max (min x.received x.maximumVAIfAppliedThisPeriod)
        (if x.injury∈[.directlyArmedConflict,.extrahazardous,.simulatedWar,.instrumentality]
          then x.attributableToThatInjury else 0)) := by
 cases h:x.injury <;> simp [serviceAmount,h,HealthPay.value] <;> grind
end TaxLaw.ProtectedLaw
