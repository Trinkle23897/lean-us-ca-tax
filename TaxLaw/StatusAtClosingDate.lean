import TaxLaw.NonresidentElectionYears
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.CodeConstructionLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)
open Returns (Couple Survivor SameStatus Surviving)
deriving instance Repr, ToJson, FromJson for Couple, Survivor, SameStatus
deriving instance DecidableEq for Surviving

structure CloseOfYear where
  status : SameStatus
  commonOrSurvivorEnd : Date
  deathOfEither : Option Date
  maker : Survivor
  authorizedRepresentativeMadeReturnForDecedent : Bool
  jointInitiallyMade : Bool
  firstIncome : Int
  secondIncome : Int
  deriving Repr, ToJson, FromJson

def executorOnly (q : CloseOfYear) :=
  q.deathOfEither.isSome && Returns.representative q.maker == .executorOnly

def disaffirmed (q : CloseOfYear) :=
  q.deathOfEither.isSome && Returns.representative q.maker == .disaffirmedBothSeparate

def permittedYear (ca : Bool) (s : Couple) :=
  s.sameBegin && (!s.differentEnds || (s.differentDueToDeath && !s.survivorRepartneredBeforeClose &&
     !s.shortYear443a1 && !(ca && s.other443a)))

def recognizedPair (s : SameStatus) :=
  (s.parties.spousesAtMeasurement || s.parties.rdpAtMeasurement) && !s.parties.decreeEndingOrSeparating

def choicePermitted (s : SameStatus) :=
  Returns.caAllowed s && (!s.stateProposedSeparate || recognizedPair s) &&
     (!s.registeredAtYearEndFederalJointBarred || (s.parties.rdpAtMeasurement && recognizedPair s))

def jointMade (ca : Bool) (q : CloseOfYear) :=
  let s := q.status
  let permission := (if ca then s.stateProposedJoint && choicePermitted s
                     else Returns.jointOK false s.parties)
  q.jointInitiallyMade && permission && !disaffirmed q &&
       (!executorOnly q || q.authorizedRepresentativeMadeReturnForDecedent)

def deathBeforeClose (q : CloseOfYear) :=
  q.deathOfEither.any (fun d => d.valid && d.stamp < q.commonOrSurvivorEnd.stamp)

def federalPermission (p : Couple) := Returns.jointOK false p

theorem federal_joint_criteria (s : Couple) :
    federalPermission s ↔ s.spousesAtMeasurement ∧ ¬s.decreeEndingOrSeparating ∧
      ¬s.nraEitherAfterElections ∧ permittedYear false s := by
  simp [federalPermission,Returns.jointOK,permittedYear,and_assoc]

theorem separate_after_disaffirmance (ca : Bool) (q : CloseOfYear) (h : disaffirmed q) :
   jointMade ca q=false := by simp [jointMade,h]

def twoYearEndings (ca : Bool) (c : Couple) : List (Norm JointEffect) :=
  let different := ¬c.sameBegin ∨ c.differentEnds
  [direction different (permittedYear ca c) "Different tax years preclude joint filing.",
   direction (different ∧ permittedYear ca c) False
      "May file jointly for the two tax years ending differently due to death."]

def authorizedSigners (q : CloseOfYear) : List (Norm JointEffect) :=
   let death := q.deathOfEither.isSome
   let survival := ¬q.maker.bothDied ∧ ¬q.maker.decedentAlreadyFiled ∧
         ¬q.maker.executorAppointedByLastDayOrAlready
   [direction death survival "Only the executor or administrator may make the joint return for the decedent.",
    direction (death ∧ survival) False "The survivor may make the return for both.",
    direction (death ∧ survival ∧ q.maker.executorAppointedAfterJointReturn) False
       "Disaffirm by filing the decedent's separate return within one year of the survivor's last filing day.",
    direction (disaffirmed q) False "The survivor's original return now constitutes a separate return."]

def initialRows (q : CloseOfYear) : JointRows :=
   let p := q.status.parties
   [[direction (federalPermission p) False
       "May file a single subtitle A return, even if one spouse has no gross income or deductions."],
    [direction p.nraEitherAfterElections False "Nonresident alien status in the year precludes joint filing."],
    twoYearEndings false p,authorizedSigners q]

def alignedEnd (ca : Bool) (q : CloseOfYear) (joint : Bool) :=
  let p := q.status.parties
  clause (joint ∧ p.differentEnds ∧ p.differentDueToDeath) False
    (JointEffect.designatedDate
       (if ca then "Both years end for §443" else "Both years end for §§15, 443 and 7851(a)(1)(A)")
       q.commonOrSurvivorEnd.stamp)

def statusRows (ca : Bool) (q : CloseOfYear) (joint : Bool) : JointRows :=
  let p := q.status.parties
  [[direction True False (if ca then "Use throughout this article." else "Use throughout this section.")],
   [direction p.sameBegin False "Determine marital status at the applicable measurement date."],
   [clause (p.sameBegin ∧ ¬p.differentEnds) (deathBeforeClose q)
      (.designatedDate "Status at year-end" q.commonOrSurvivorEnd.stamp)],
   [clause (p.sameBegin ∧ deathBeforeClose q) False
      (.designatedDate "Status at death" (q.deathOfEither.getD q.commonOrSurvivorEnd).stamp)],
   [direction p.decreeEndingOrSeparating False
      (if ca then "Divorce, termination of partnership or separate maintenance ends spousal treatment."
       else "A decree of divorce or separate maintenance ends married treatment.")],
   [clause joint False (.recalculatedTotalIncome (q.firstIncome+q.secondIncome) true)]]

def californiaStatus (q : CloseOfYear) : JointRows :=
   let s := q.status
   let paired := recognizedPair s
   let separate := paired && Returns.separateException s
   let useSeparate := separate && s.stateProposedSeparate
   let partners := paired && s.parties.rdpAtMeasurement && s.registeredAtYearEndFederalJointBarred
   [[direction s.requiredFederal (useSeparate ∨ partners) "Use the federal filing status for the same year.",
     direction (choicePermitted s) (s.stateProposedJoint ∧ disaffirmed q)
       "Proposed state filing status is authorized."],
    [direction s.erroneousFederalStatus False "FTB may correct the status under §19033."],
    [direction (s.federalUsedJoint ∧ s.eitherNonresidentSomePart) useSeparate
       "File a joint nonresident California return."],
    [direction (¬s.requiredFederal ∧ s.statusAvailableUnderFederalRules) partners
       "May use a status for which the person would qualify on a required federal return."],
    [direction separate False "May make separate state returns despite the federal status."],
    [direction (paired ∧ s.activeArmedForcesOrAuxiliary) False "Active armed or auxiliary service qualifies."],
    [direction (paired ∧ s.fullNonresidentNoCAIncome) False "Full-year nonresidence without California income qualifies."],
    [direction partners False "Choose a joint return or separate returns under the spousal standards of §6013.",
     direction (partners ∧ s.stateProposedSeparate) False "Apply the same limits and conditions as separate spouses."],
    [direction s.jointAlreadyAfterSeparateDeadline separate "No switch to separate returns."],
    twoYearEndings true s.parties, authorizedSigners q]

def regularFile (rdp : Bool) : CloseOfYear :=
   let couple : Couple := ⟨!rdp,rdp,false,true,false,false,false,false,false,false⟩
   let status : SameStatus :=
      ⟨couple,true,true,!rdp,!rdp,true,false,false,false,false,rdp,false,false⟩
   ⟨status,⟨2025,12,31⟩,none,⟨false,false,false,false,false⟩,false,true,90000,150000⟩

theorem rdp_only_joint_in_state :
   jointMade false (regularFile true)=false ∧ jointMade true (regularFile true)=true ∧
   jointMade false (regularFile false)=true := by decide +kernel
end TaxLaw.CodeConstructionLaw
