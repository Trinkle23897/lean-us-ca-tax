import TaxLaw.StatutoryCheck
import TaxLaw.MaternityBenefits

namespace TaxLaw.CheckGroupContracts
open Lean StatutoryCheck HealthPlans
open California (Date)

def Group (s : Scope) :=
  s.isGroup5000b1 ∧ ¬s.governmental ∧ ¬s.qualifiedSmallEmployerReimbursement ∧
  match category s.benefit with
  | 1 => False
  | 2 => ¬s.separateInstrument ∧ ¬s.nonintegral
  | 3 => ¬(s.separateInstrument ∧ s.uncoordinated ∧ s.eventPaymentIndependent)
  | 4 => ¬s.separateInstrument
  | _ => True

theorem category_exclusions (n : Nat) (s : Scope) :
    applies n s ↔ Group s ∧ (n = 9826 ∨ 1 < s.participatingEmployeesFirstDay) := by
  simp only [applies,Group,excepted]
  split <;> simp <;> grind

structure Contract where
  plan : Scope
  yearStart : Date
  contractOrRenewal : Date
  providesPharmacyManagement : Bool
  managerFailurePersonDays : Nat
  deriving Repr, ToJson, FromJson

structure Start where
  requireManagerReport : Bool
  includeManagerAsEmployerForThisFailure : Bool
  dollarsBefore4980DRelief : Nat
  deriving Repr, ToJson, DecidableEq

def dates (x : Contract) := x.yearStart.valid && x.contractOrRenewal.valid
def reports (x : Contract) := pbm x.plan x.yearStart x.contractOrRenewal && x.providesPharmacyManagement

def assess (x : Contract) : Outcome Start :=
  if !dates x then .needs "Check plan and contract dates."
  else if reports x then .ordinary ⟨true,true,100*x.managerFailurePersonDays⟩ else .ordinary ⟨false,false,0⟩

def Pharmacy (x : Contract) (v : Outcome Start) :=
  let active := Group x.plan ∧ 20280803 ≤ min x.yearStart.stamp x.contractOrRenewal.stamp ∧ x.providesPharmacyManagement
  (¬dates x ∧ v = .needs "Check plan and contract dates.") ∨ (dates x ∧
    ((active ∧ v = .ordinary ⟨true,true,x.managerFailurePersonDays*100⟩) ∨
     (¬active ∧ v = .ordinary ⟨false,false,0⟩)))

theorem two_dates (x : Contract) (v : Outcome Start) : assess x = v ↔ Pharmacy x v := by
  have d : pbmStart.stamp = 20280803 := by rw [starts_august]; rfl
  have scope : applies 9826 x.plan ↔ Group x.plan := by simp [category_exclusions]
  have dateTest : 20280803 ≤ min x.yearStart.stamp x.contractOrRenewal.stamp ↔
      20280803 ≤ x.yearStart.stamp ∧ 20280803 ≤ x.contractOrRenewal.stamp := by omega
  simp [assess,Pharmacy,dates,reports,pbm,scope,d,dateTest,Nat.mul_comm 100]
  grind

def oldYear : Contract := ⟨ordinary 1,⟨2025,1,1⟩,⟨2025,3,31⟩,true,3⟩
def managers := rule Pharmacy assess two_dates oldYear

theorem no_group_size_escape :
    assess oldYear = .ordinary ⟨false,false,0⟩ ∧
    assess {oldYear with yearStart := ⟨2028,8,3⟩,contractOrRenewal := ⟨2028,8,2⟩} = .ordinary ⟨false,false,0⟩ ∧
    assess {oldYear with yearStart := ⟨2028,8,3⟩,contractOrRenewal := ⟨2028,8,3⟩} = .ordinary ⟨true,true,300⟩ :=
    by decide +kernel

structure Coverage where
  plan : Scope
  coveredMaternityStay : Bool
  insuredAndRegulatedByState : Bool
  stateGuaranteesHours : Bool
  stateRequiresProfessionalGuidelines : Bool
  stateLeavesDecisionToProviderWithMother : Bool
  caesarean : Bool
  coveredHours : Nat
  providerAndMotherChoseDischarge : Bool
  requiresAuthorization : Bool
  eligibilityDeniedSolelyToAvoidLaw : Bool
  motherInducement : Bool
  penalizesCompliantProvider : Bool
  rewardsNoncompliance : Bool
  laterHoursRestrictedOrMoreExpensive : Bool
  deriving Repr, ToJson, FromJson

def state (x : Coverage) := x.insuredAndRegulatedByState && (x.stateGuaranteesHours ||
    x.stateRequiresProfessionalGuidelines || x.stateLeavesDecisionToProviderWithMother)

def stay (x : Coverage) : Stay :=
  ⟨(if state x then .otherQualifyingStateLaw else .federalOnly),x.plan,x.coveredMaternityStay,
   x.caesarean,x.coveredHours,x.providerAndMotherChoseDischarge,false,x.requiresAuthorization,
   x.eligibilityDeniedSolelyToAvoidLaw || x.motherInducement || x.penalizesCompliantProvider ||
     x.rewardsNoncompliance,!x.laterHoursRestrictedOrMoreExpensive,true⟩

structure Review where
  comparisonHours : Nat
  violatesCoverage : Bool
  mustRemainHospitalized : Bool
  deriving Repr, ToJson, DecidableEq

def entitlement (x : Coverage) : Outcome Review :=
  let t := stay x
  if federalStay t then .ordinary ⟨minimumHours t,violates9811 t,false⟩ else .outside

def Governs (x : Coverage) :=
  Group x.plan ∧ 2 ≤ x.plan.participatingEmployeesFirstDay ∧ x.coveredMaternityStay ∧
  ¬(x.insuredAndRegulatedByState ∧
   (x.stateGuaranteesHours ∨ x.stateRequiresProfessionalGuidelines ∨ x.stateLeavesDecisionToProviderWithMother))

def Complies (x : Coverage) (h : Nat) :=
  (h ≤ x.coveredHours ∨ x.providerAndMotherChoseDischarge) ∧
  ¬x.requiresAuthorization ∧ ¬x.eligibilityDeniedSolelyToAvoidLaw ∧ ¬x.motherInducement ∧
    ¬x.penalizesCompliantProvider ∧ ¬x.rewardsNoncompliance ∧ ¬x.laterHoursRestrictedOrMoreExpensive

def Childbirth (x : Coverage) (v : Outcome Review) :=
  let hours := if x.caesarean then 96 else 48
  (¬Governs x ∧ v = .outside) ∨ (Governs x ∧ ∃ failed,
    (failed = false ↔ Complies x hours) ∧ v = .ordinary ⟨hours,failed,false⟩)

theorem coverage_limit (x : Coverage) (v : Outcome Review) : entitlement x = v ↔ Childbirth x v := by
  have appliesHere : federalStay (stay x) ↔ Governs x := by
    simp [federalStay,stay,category_exclusions,state,Governs]
    grind
  have ok : violates9811 (stay x) = false ↔ Complies x (if x.caesarean then 96 else 48) := by
    simp [violates9811,limited,minimumHours,commonBreach,stay,Complies]
    grind
  simp only [Childbirth,entitlement,←appliesHere,←ok]
  cases federalStay (stay x) <;> cases violates9811 (stay x) <;> simp [minimumHours,stay] <;> exact eq_comm

def delivery : Coverage :=
  ⟨ordinary 8,true,false,false,false,false,true,62,true,true,false,false,false,false,false⟩
def maternity := rule Childbirth entitlement coverage_limit delivery

theorem authorization :
    entitlement delivery = .ordinary ⟨96,true,false⟩ ∧
    entitlement {delivery with requiresAuthorization := false} = .ordinary ⟨96,false,false⟩ :=
    by decide +kernel
end TaxLaw.CheckGroupContracts
