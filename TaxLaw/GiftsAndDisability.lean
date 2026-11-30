import TaxLaw.IssuingState
import TaxLaw.FosterPayer
import TaxLaw.FederalRateYears

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open ProtectedLaw

def giftRows102 (x : HealthPay.Gift) : List EstimateLine :=
  let ok := (giftPortion x).isSome
  let income := baseLine ok x.incomePortionIncludingSubchapterJ
  let wages := x.transferredByOrForEmployerToEmployee
  [baseLine ok (HealthPay.giftPart x),income,income,income,
   taxLine ok "Periodic and subchapter J income is income from property.",
   taxLine wages "Employer transfer exception.",taxLine wages "Test §§74(c) and 132(e)."]

def bondRows103 (q : Coupon.Issuer × Alt.Bond) : List EstimateLine :=
  let (issuer,b) := q
  let area := Coupon.place issuer
  let z := Coupon.municipal issuer b
  let deny := fun k => baseLine (area.isSome && k) 0
  let place := taxLine area.isSome "State or local bond."
  [baseLine z.isSome (if z.getD false then b.interest else 0) ++ missingEstimate z.isNone "Check special or tribal authority.",
   deny (Alt.bars103 b),deny (Alt.isPrivate b.uses && !Alt.privateQualified b),deny b.arbitrage,deny (!b.meets149),
   place,place,taxLine (area==some .dc || area==some .possession) "Included in state definition."]

structure PersonalInjury104 where
  award : HealthPay.Compensation
  contribution404treatedAsUntaxedEmployer : Nat
  allowance : Allowance104
  entitledAt1975Cutoff : Bool
  serviceOrContractAt1975Cutoff : Bool
  deriving Repr, ToJson, FromJson

def service104 (p : PersonalInjury104) :=
  {p.allowance with
    entitledBySeptember241975OrMemberReserveOrWrittenBindingOnThatDay :=
      p.entitledAt1975Cutoff || p.serviceOrContractAt1975Cutoff}

def netHealthAward (p : PersonalInjury104) :=
  let s := service104 p
  let form := match p.award.form with
    | .accidentOrHealth n => HealthPay.Injury.accidentOrHealth (n+p.contribution404treatedAsUntaxedEmployer)
    | .serviceDisability .. => .serviceDisability s.entitledBySeptember241975OrMemberReserveOrWrittenBindingOnThatDay
        (if s.injury == .other then 0 else s.attributableToThatInjury) s.maximumVAIfAppliedThisPeriod
    | k => k
  {p.award with form}

def injuryRows104 (p : PersonalInjury104) : List EstimateLine :=
  let s := service104 p
  let a := netHealthAward p
  let kind : Nat := match a.form with
    | .workersCompensation => 1 | .damages _ => 2 | .accidentOrHealth _ => 3 | .serviceDisability .. => 4
    | .disabilityFrom692c2 => 5 | .public1201 => 6 | .stateDependentsLineOfDuty _ => 7
  let d := match a.form with | .damages d => d | _ => ⟨false,false,0,false,false,false,false⟩
  let eligible := HealthPay.verified a && (kind != 4 || ((serviceAmount s).isSome && a.amount == s.received))
  let benefit := fun k => baseLine (eligible && k) (HealthPay.section104 a)
  let basis := fun n => benefit (kind==n)
  let connected := s.injury != .other
  let vested := p.entitledAt1975Cutoff || p.serviceOrContractAt1975Cutoff
  let va := s.maximumVAIfAppliedThisPeriod
  let qualifying := vested || (connected && s.attributableToThatInjury>0) || va>0
  let combat := fun k => baseLine (eligible && kind==4 && k) s.attributableToThatInjury
  let wc := d.wrongfulDeath && d.onlyPunitiveUnderLawAtSep131995
  [benefit true ++ missingEstimate (!eligible) "Check deductions, award and service limits.",
   basis 1,basis 2,basis 3,basis 4,basis 5,benefit (kind≥6),basis 6,basis 7,
   baseLine (kind==7) (a.amount - HealthPay.value a.amount a.form),
   baseLine (kind==3) p.contribution404treatedAsUntaxedEmployer ++
      baseLine (kind==2 && d.emotionalDistress && !d.becauseOfPhysicalInjuryOrSickness) d.medical213ForDistress,
   taxLine (kind==4 && !qualifying) "Service exclusion barred.",
   benefit (kind==4 && qualifying),benefit (kind==4 && p.entitledAt1975Cutoff),
   benefit (kind==4 && p.serviceOrContractAt1975Cutoff),combat connected,baseLine (kind==4 && va>0) va,
   combat connected,combat (connected && s.injury != .instrumentality),
   combat (s.injury== .directlyArmedConflict),combat (s.injury== .extrahazardous),
   combat (s.injury== .simulatedWar),combat (s.injury== .instrumentality),
   combat (connected && !vested && va==0),baseLine (kind==4 && qualifying) (min va a.amount),
   benefit (HealthPay.wrongful d),taxLine d.wrongfulDeath "Wrongful death action.",
   taxLine wc "State allowed only punitive damages.",taxUnless wc d.filedBeforeStateAllowedNonpunitive "Exception terminated.",
   taxLine (kind==3) "See §106.",taxLine (kind==4) "Test disability retirement restrictions in 10 U.S.C. §1403."]

def distress104 (medical : Nat) : PersonalInjury104 :=
  ⟨⟨.damages ⟨false,true,medical,false,false,false,false⟩,10000,0,0⟩,0,⟨true,false,0,.other,0,0⟩,false,false⟩

theorem distress_ceiling104 :
    recovery104 (netHealthAward (distress104 900)) = some (900,0,9100) ∧
    recovery104 (netHealthAward (distress104 12000)) = some (10000,0,0) := by decide

end TaxLaw.IncomeDeductionsLaw
