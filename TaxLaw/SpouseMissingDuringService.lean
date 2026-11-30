import TaxLaw.NonresidentElectionYears
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.CodeConstructionLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)

structure MissingYear where
  uniformedEntitledToPay37_552 : Bool
  employeeEntitledToPay5_5562 : Bool
  missingBecauseOfCombatZoneService112 : Bool
  designatedVietnamZone : Bool
  cessationDesignated : Option Date
  otherwiseEntitledToFileJoint : Bool
  electedByProperJointReturn : Bool
  eitherRevokedByExtendedDueDate : Bool
  disaffirmedUnder6013a3 : Bool
  forPurposeOf692 : Bool
  deriving Repr, ToJson, FromJson

def qualifyingAbsence (m : MissingYear) :=
   (m.uniformedEntitledToPay37_552 || m.employeeEntitledToPay5_5562) &&
    m.missingBecauseOfCombatZoneService112

-- None means no date of termination has been designated. §112
-- designation and statutory pay status are legal inputs.
def mayElectMissing (beginDay : Date) (m : MissingYear) :=
   beginDay.valid && qualifyingAbsence m && m.otherwiseEntitledToFileJoint &&
     (m.designatedVietnamZone || m.cessationDesignated.all
        (fun d => d.valid && beginDay.stamp ≤ (Procedure.months d 24).stamp))

def revokedMissing (m : MissingYear) :=
  m.eitherRevokedByExtendedDueDate || m.disaffirmedUnder6013a3

def deemAlive (starts : Date) (m : MissingYear) :=
  mayElectMissing starts m && m.electedByProperJointReturn && !revokedMissing m && !m.forPurposeOf692

def missingRows (starts : Date) (m : MissingYear) : JointRows :=
   let allow := mayElectMissing starts m
   let made := allow ∧ m.electedByProperJointReturn
   let revoked := revokedMissing m
   [[direction True False "Apply these rules for section 6013 and subtitle A."],
    [direction allow False "Spouse is eligible to elect."],
    [direction (qualifyingAbsence m) False "Missing status arose from combat zone service."],
    [direction (allow ∧ ¬m.designatedVietnamZone) False "Tax year begins within the statutory window."],
    [direction allow False "May elect the joint return. The Vietnam rule has no two-year cutoff."],
    [direction made revoked "Election under subsection (a) remains in effect for this year."],
    [direction made revoked "Valid even if the missing person died before this year."],
    [direction made (revoked ∨ m.forPurposeOf692)
       "Determine liability of the person, spouse and estate as if the person lived all year."],
    [direction (m.uniformedEntitledToPay37_552 ∨ m.employeeEntitledToPay5_5562)
       False "Qualifies for missing status in the pay period."],
    [direction m.uniformedEntitledToPay37_552 False "Uniformed service missing pay under 37 USC 552."],
    [direction m.employeeEntitledToPay5_5562 False "Employee missing pay under 5 USC 5562."],
    [direction allow False "Elect by filing a joint return under the prescribed regulations.",
     direction made False "Either spouse may revoke through the extended due date. An executor may disaffirm.",
     direction (made ∧ revoked) False "Election revoked."]]

theorem missing_estate_iff (d : Date) (m : MissingYear) :
    claimAt (decidePlan ⟨"US:6013",missingRows d m⟩) 7 0 =
       some (.enacted (.rule "Determine liability of the person, spouse and estate as if the person lived all year.")) ↔
    deemAlive d m := by
   rw [every_effect_iff]
   simp [claimAt,missingRows,clause,direction,deemAlive,and_assoc]

theorem member_relief_preserved (d : Date) (m : MissingYear) :
   deemAlive d {m with forPurposeOf692:=true}=false := by simp [deemAlive]

def noMissing : MissingYear := ⟨false,false,false,false,none,false,false,false,false,false⟩
def absentInZone (endDay : Date) : MissingYear :=
  ⟨true,false,true,false,some endDay,true,true,false,false,false⟩

theorem year_start_is_inclusive :
  mayElectMissing ⟨2025,1,1⟩ (absentInZone ⟨2023,1,1⟩) ∧
  mayElectMissing ⟨2025,1,1⟩ (absentInZone ⟨2022,12,31⟩)=false := by decide +kernel
end TaxLaw.CodeConstructionLaw
