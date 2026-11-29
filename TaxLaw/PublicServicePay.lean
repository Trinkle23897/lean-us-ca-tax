import TaxLaw.UniformedPay

namespace TaxLaw.Uniform
open SourceReading Lean

inductive Rank
  | enlisted | warrant | commissioned
  deriving DecidableEq

structure Combat where
  /-- Only compensation attributable to active service, not retirement. -/
  activePay : Nat
  month : Date
  enteredDesignatedZoneDuringActivePeriod : Bool
  hospitalizedFromZoneService : Bool
  conflictEnded : Option Date
  vietnam : Bool
  qualifiedMissingStatusNotUnauthorized : Bool
  rank : Rank
  highestBasicPay : Nat
  authorizedSpecialPay : Nat

def zoneMonth (x : Combat) : Bool :=
  x.enteredDesignatedZoneDuringActivePeriod ||
    (x.hospitalizedFromZoneService && (!x.vietnam || x.month.stamp ≤ 19780131) &&
      x.conflictEnded.all (fun last => x.month.stamp ≤ (ISO.afterMonths last 24).stamp))

def maximum (x : Combat) := x.highestBasicPay + x.authorizedSpecialPay
def officerLimit (x : Combat) := x.rank == .commissioned && !x.qualifiedMissingStatusNotUnauthorized
def combatPay (x : Combat) :=
  if officerLimit x then min x.activePay (maximum x) else x.activePay
def combatService : Article "US:112" :=
  ⟨checked (fun x => x.month.valid && x.month.day == 1 &&
             (zoneMonth x || x.qualifiedMissingStatusNotUnauthorized))
     officerLimit Combat.activePay (fun x => min x.activePay (maximum x)) combatPay (fun _ _ => rfl)⟩

theorem warrant_no_cap (x : Combat) (h : x.rank = .warrant) : combatPay x = x.activePay := by
  simp [combatPay,officerLimit,h]

theorem army_guide :
    let x := Combat.mk 12000 ⟨2025,9,1⟩ true false none false false .commissioned 10758 225
    combatPay x = 10983 ∧ combatPay {x with authorizedSpecialPay := 0} = 10758 := by decide +kernel

inductive Allowance
  | fixed19860909 (thenExcludable : Bool) (base indexedOrDeathAdjustment : Nat)
  | dependentCareAtEnactment | travel2613 | stateBonusOnlyForCombat
  | personalVehicle | unrelated

def qualify (paid : Nat) : Allowance → Nat
  | .fixed19860909 was base change => if was then min paid (base+change) else 0
  | .personalVehicle | .unrelated => 0
  | _ => paid

def serviceBenefit : Article "US:134" :=
  ⟨direct (fun x : Bool × Nat × Allowance => x.1) (fun x => qualify x.2.1 x.2.2)⟩

structure Hazard where
  sectionOr2a3 : Nat
  bosniaCroatiaMacedonia : Bool
  entitledAt19960320 : Bool
  stillInPayPeriod : Bool
  overseasJointEndeavorAwayFromStation : Bool

def designated (x : Hazard) :=
  x.entitledAt19960320 && x.stillInPayPeriod &&
  ((x.bosniaCroatiaMacedonia && [2,112,692,7508].contains x.sectionOr2a3) ||
   (x.sectionOr2a3 == 7508 && x.overseasJointEndeavorAwayFromStation))

def hazardZone : Article "CA:17142.5" := ⟨direct designated Hazard.sectionOr2a3⟩

theorem outside_three (x : Hazard) (h : x.bosniaCroatiaMacedonia = false)
    (p : designated x = true) : x.sectionOr2a3 = 7508 := by
  simp [designated,h] at p; grind

structure Guard where
  year : Nat
  chapter850DeathOnDutyGuardOrNavalMilitia : Bool
  survivingSpouseOrDesignee : Bool
  amount : Nat

def guardDeath : Article "CA:17132.4" :=
  ⟨direct (fun x => x.year ≥ 2005 && x.chapter850DeathOnDutyGuardOrNavalMilitia &&
    x.survivingSpouseOrDesignee) Guard.amount⟩

structure Volunteer where
  memberFireOrMedicalOrganization : Bool
  requiredLocalServicesWrittenAgreement : Bool
  monthsServed : Nat
  taxesBeforeBenefit : Nat
  qualifiedTaxBenefit : Nat
  localPayment : Nat
  serviceExpenses : Nat

def paymentLimit (v : Volunteer) := min (50*v.monthsServed) v.localPayment
def volunteerEffect (v : Volunteer) :=
  (paymentLimit v + v.qualifiedTaxBenefit, v.taxesBeforeBenefit-v.qualifiedTaxBenefit,
    v.serviceExpenses-paymentLimit v)
def volunteer : Article "US:139B" := ⟨direct
  (fun v => v.memberFireOrMedicalOrganization && v.requiredLocalServicesWrittenAgreement && v.monthsServed ≤ 12)
  volunteerEffect⟩

theorem no_duplicate_volunteer (v : Volunteer) :
    (volunteerEffect v).2.2 + min v.serviceExpenses (paymentLimit v) = v.serviceExpenses ∧
    paymentLimit v ≤ 50*v.monthsServed := by
  simp [volunteerEffect,paymentLimit]; omega

structure Responder where
  year : Nat
  firstResponderServiceAnd402Plan : Bool
  paymentsOtherwiseTaxable : Nat
  preceding12Month104a1CeasingAtRetirement : Nat
  partialDays : Option Nat

def annualized (s : Responder) : Option Nat :=
  let base := s.preceding12Month104a1CeasingAtRetirement
  match s.partialDays with
  | none => some base
  | some d => if d = 0 || d ≥ 366 then none else some ((2*base*365+d)/(2*d))

def qualifiesResponder (s : Responder) := s.year ≥ 2027 && s.firstResponderServiceAnd402Plan
def responderRule := direct qualifiesResponder
  (fun s => (annualized s).map (min s.paymentsOtherwiseTaxable))

def responders : Article "US:139C" := ⟨responderRule⟩
def stateResponders : Article "CA:17156.2" := ⟨responderRule⟩

theorem begins_2027 :
    let v := Responder.mk 2027 true 40000 3000 (some 30)
    qualifiesResponder {v with year := 2026} = false ∧
    qualifiesResponder v ∧ annualized v = some 36500 := by decide +kernel

end TaxLaw.Uniform
