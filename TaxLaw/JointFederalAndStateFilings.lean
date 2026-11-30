import TaxLaw.StatusAtClosingDate
import TaxLaw.CaliforniaLateFiling
import TaxLaw.SpouseMissingDuringService
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.CodeConstructionLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)

structure FamilyFiling where
  ordinary : CloseOfYear
  taxableYearStart : Date
  missing : MissingYear
  -- ordinary.status.parties.nraEitherAfterElections covers any residual
  -- bar on the other spouse. These elections concern the tested spouse.
  testedSpouseNRAWithoutElection : Bool
  g : MixedElection
  h : ResidentTransition
  fromSeparate : Option SwitchReturns
  deriving Repr, ToJson, FromJson

def nraForJoint (q : FamilyFiling) :=
    q.ordinary.status.parties.nraEitherAfterElections ||
      (q.testedSpouseNRAWithoutElection && !effectiveG q.taxableYearStart.year q.g && !effectiveH q.h)

def adjustedFamily (q : FamilyFiling) : CloseOfYear :=
  let s := q.ordinary.status
  {q.ordinary with status:={s with parties:={s.parties with nraEitherAfterElections:=nraForJoint q}}}

def specialJoint (q : FamilyFiling) :=
   mayElectMissing q.taxableYearStart q.missing &&
    q.missing.electedByProperJointReturn && !revokedMissing q.missing

def effectiveInitialMarriage (q : FamilyFiling) :=
  federalPermission (adjustedFamily q).status.parties || specialJoint q

def checkedSwitch (q : FamilyFiling) : SwitchReturns :=
  let d := q.fromSeparate.getD (switchedOn q.ordinary.commonOrSurvivorEnd)
  let applied := q.fromSeparate.isSome && d.election.x.separateFiledAndJointWasPermissible &&
                 effectiveInitialMarriage q
  {d with election:={d.election with x:={d.election.x with separateFiledAndJointWasPermissible:=applied}}}

def federalFiled (q : FamilyFiling) :=
   jointMade false (adjustedFamily q) || specialJoint q || switched false (checkedSwitch q)

def federalFamilyRows (q : FamilyFiling) : JointRows :=
  let s := adjustedFamily q
  let j := federalFiled q
  initialRows s ++ jointSwitchRows (checkedSwitch q) ++ [[alignedEnd false s j]] ++
  statusRows false s j ++ [[direction True False "Subsection (e) was repealed in 1998."]] ++
  missingRows q.taxableYearStart q.missing ++ electionRows q.taxableYearStart.year q.g q.h

inductive JointReading where
 | federalFamily (caseFile : FamilyFiling)
 | stateFamily (caseFile : CloseOfYear)
 | commonYearEnd (caseFile : CloseOfYear)
 | commonLiability (caseFile : CloseOfYear)
 deriving Repr, ToJson, FromJson

def jointStatute : JointReading → Plan JointEffect
 | .federalFamily q => ⟨"US:6013",federalFamilyRows q⟩
 | .stateFamily q => ⟨"18521",californiaStatus q⟩
 | .commonYearEnd q => sentence "18531.5" (alignedEnd true q (jointMade true q))
 | .commonLiability q => ⟨"18532",statusRows true q (jointMade true q)⟩

theorem one_spouse_residency_cannot_fix_other (q : FamilyFiling)
  (other : q.ordinary.status.parties.nraEitherAfterElections) :
   federalPermission (adjustedFamily q).status.parties=false := by
   simp [federalPermission,Returns.jointOK,adjustedFamily,nraForJoint,other]

theorem first_joint_requires_spouses (q : FamilyFiling)
  (noMissingElection : specialJoint q=false) (allowed : effectiveInitialMarriage q) :
   q.ordinary.status.parties.spousesAtMeasurement ∧ nraForJoint q=false := by
   simp [effectiveInitialMarriage,noMissingElection,federal_joint_criteria,adjustedFamily] at allowed
   grind

theorem joint_amount_in_6013d (q : FamilyFiling) :
  claimAt (decidePlan (jointStatute (.federalFamily q))) 28 0 =
    some (.enacted (.recalculatedTotalIncome (q.ordinary.firstIncome+q.ordinary.secondIncome) true)) ↔
  federalFiled q := by
  rw [every_effect_iff]
  change (∃ s, some (clause (federalFiled q) False
    (JointEffect.recalculatedTotalIncome (q.ordinary.firstIncome+q.ordinary.secondIncome) true))=some s ∧
     s.condition ∧ ¬s.exception ∧ s.effect=_) ↔ _
  simp [clause]

def marriedElection (residentNow : Bool) : FamilyFiling :=
   ⟨regularFile false,⟨2025,1,1⟩,noMissing,true,mixedExample residentNow,noTransition,none⟩

def lateFamily (dayLate : Bool) : FamilyFiling :=
   ⟨{regularFile false with jointInitiallyMade:=false},⟨2025,1,1⟩,noMissing,false,
     noMixed,noTransition,some (federalWindow dayLate)⟩

def deathAndFiling (disaffirm : Bool) : CloseOfYear :=
  let s := regularFile false
  let p := {s.status.parties with differentEnds:=true, differentDueToDeath:=true}
  {s with
    status:={s.status with parties:=p}
    deathOfEither:=some ⟨2025,7,22⟩
    maker:=⟨false,false,false,true,disaffirm⟩}

theorem election_changes_final_status :
    federalFiled (marriedElection true)=true ∧ federalFiled (marriedElection false)=false ∧
    federalFiled (lateFamily false)=true ∧ federalFiled (lateFamily true)=false ∧
    jointMade true (deathAndFiling false)=true ∧ jointMade true (deathAndFiling true)=false := by
   decide +kernel

abbrev JointReadingOutcome := Judgments JointEffect
abbrev filingProfileRule := readPlan jointStatute

theorem filingProfile_cases (k : String) (x : JointReading) (v : JointReadingOutcome) :
    resolve (filingProfileRule k) x=some v ↔ permits (filingProfileRule k) x v :=
  prescribed_effect (filingProfileRule k) x v
end TaxLaw.CodeConstructionLaw
