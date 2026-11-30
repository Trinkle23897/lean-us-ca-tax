import TaxLaw.ContinuingAuthorities
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.CodeConstructionLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open Construction (Time LocalBody)
deriving instance Repr, ToJson, FromJson for Time, LocalBody

inductive Gender where
 | masculine | feminine | neuter
 deriving Repr, ToJson, FromJson, DecidableEq

inductive CivilRole where
 | individual | firm | partnership | generalPartner | llc | registeredLLP | foreignLLP
 | association | corporation | company | syndicate | estate | trust | businessTrust
 | otherOrganization | trustee | bankruptcyTrustee | receiver | executor
 | administrator | assignee | unlistedRole
 deriving Repr, ToJson, FromJson, DecidableEq

def listedFiduciary : CivilRole → Bool
 | .trustee | .bankruptcyTrustee | .receiver | .executor | .administrator | .assignee => true
 | _ => false

def addedPartnership (role : CivilRole) :=
  role == .llc || role == .registeredLLP || role == .foreignLLP

inductive WritingKind where
 | notice | report | petition | permit | statement | record | other
 deriving Repr, ToJson, FromJson, DecidableEq

inductive WordUse where
 | writtenRecord (recorded ordinarilyVisuallyComprehensible : Bool) (kind : WritingKind)
      (requiredByCode english : Bool)
 | sectionReference (namedStatute : Option String) (thisSection : String) (namedSection : Option String)
 | tenseScope (word reference : Time)
 | genderScope (word reference : Gender)
 | stateSpouse (married registeredUnder297_5 : Bool)
 | numberScope (writtenPlural referringToPlural : Bool)
 | cityScope (body : LocalBody)
 | countyScope (body : LocalBody)
 | modalVerb (verb : String)
 | affirmedOath (sworn affirmed written signed underPenaltyOfPerjury : Bool)
 | signedMark (isMark madeAsCivilCodeRequires : Bool)
 | civilPerson (division : Nat) (role : CivilRole)
 | stateController
 | localAuditor (body : LocalBody) (jobTitle : String)
 | propertyAssessee (propertyOrTaxAssessedToPerson : Bool)
 | partnershipScope (division : Nat) (role : CivilRole) (differentContextOrSpecificProvision : Bool)
 deriving Repr, ToJson, FromJson

inductive WordReading where
 | included | recognizedWriting | englishWritingRequired | formRequirementMet
 | sectionOf (statute : String) | subdivisionOf (sectionNumber : String)
 | mandatory | permissive | markForSignatureOrSubscription | stateController
 | chiefAccountingOfficer | assessee
 deriving Repr, ToJson, DecidableEq

-- In an inclusive definition a failed match only denies this extension.
-- A trustee may separately qualify as an individual, for example.
def meanings : WordUse → Plan WordReading
 | .writtenRecord recorded visual kind required english =>
    let message := recorded ∧ visual
    let duty := required ∧ kind ≠ .other
    ⟨"8",[[clause message False .recognizedWriting,clause duty False .englishWritingRequired,
           clause (duty ∧ message ∧ english) False .formRequirementMet]]⟩
 | .sectionReference statute current named =>
    ⟨"10",[[clause True statute.isSome (.sectionOf "RTC"),
            clause statute.isSome False (.sectionOf (statute.getD "RTC")),
            clause True named.isSome (.subdivisionOf current),
            clause named.isSome False (.subdivisionOf (named.getD current))]]⟩
 | .tenseScope w t => sentence "11"
    (clause (w=t ∨ w = .present ∨ (w = .future ∧ t = .present)) False .included)
 | .genderScope w g => sentence "12" (clause (w=g ∨ w = .masculine) False .included)
 | .stateSpouse married rdp => sentence "12.2" (clause (married ∨ rdp) False .included)
 | .numberScope .. => sentence "13" (clause True False .included)
 | .cityScope b => sentence "14" (clause (b = .incorporatedCity ∨ b = .cityAndCounty ∨
    b = .municipalCorporation ∨ b = .municipality ∨ b = .town ∨ b = .incorporatedTown) False .included)
 | .countyScope b => sentence "15" (clause (b = .county ∨ b = .cityAndCounty) False .included)
 | .modalVerb w => ⟨"16",[[clause (w.toLower="shall") False .mandatory,
                          clause (w.toLower="may") False .permissive]]⟩
 | .affirmedOath sworn affirmed written signed perjury =>
    sentence "17" (clause (sworn ∨ affirmed ∨ (written ∧ signed ∧ perjury)) False .included)
 | .signedMark mark proper =>
    sentence "18" (clause mark (¬proper) .markForSignatureOrSubscription)
 | .civilPerson d r =>
    ⟨"19",[[clause (r ≠ .unlistedRole ∧ ¬listedFiduciary r) False .included,
            clause (d=2 ∧ listedFiduciary r) False .included]]⟩
 | .stateController => sentence "21" (clause True False .stateController)
 | .localAuditor b _ => sentence "22"
    (clause (Construction.isCity b ∨ Construction.isCounty b) False .chiefAccountingOfficer)
 | .propertyAssessee named => sentence "23" (clause named False .assessee)
 | .partnershipScope d role special =>
    sentence "28.5" (clause (d=1 ∧ addedPartnership role) special .included)

theorem tense_matches (w t : Time) :
    claimAt (decidePlan (meanings (.tenseScope w t))) 0 0=some (.enacted .included) ↔
        Construction.includesTense w t := by cases w <;> cases t <;> decide

theorem political_overlap (p : LocalBody) :
    (claimAt (decidePlan (meanings (.cityScope p))) 0 0 = some (.enacted .included) ∧
     claimAt (decidePlan (meanings (.countyScope p))) 0 0 = some (.enacted .included)) ↔
    p = .cityAndCounty := by cases p <;> decide

theorem auditor_does_not_depend_on_title (p : LocalBody) (a b : String) :
    meanings (.localAuditor p a) = meanings (.localAuditor p b) := rfl

theorem partner_is_spouse (x : Returns.Couple) (h : Returns.jointOK true x) :
    decidePlan (meanings (.stateSpouse x.spousesAtMeasurement x.rdpAtMeasurement)) =
      [[.enacted .included]] := by
  have sp := Construction.state_joint_needs_partner x h
  simp only [Construction.isSpouse,Bool.or_eq_true] at sp
  simp [decidePlan,meanings,sentence,clause,judge,sp]

theorem civil_fiduciary_only_second (d : Nat) (r : CivilRole) (h : listedFiduciary r) :
    claimAt (decidePlan (meanings (.civilPerson d r))) 0 1 = some (.enacted .included) ↔ d=2 := by
  simp [claimAt,decidePlan,meanings,clause,judge,h]

abbrev WordUseOutcome := Judgments WordReading
abbrev wordSenseRule := readPlan meanings

theorem wordSense_cases (k : String) (x : WordUse) (v : WordUseOutcome) :
    resolve (wordSenseRule k) x=some v ↔ permits (wordSenseRule k) x v :=
  prescribed_effect (wordSenseRule k) x v
end TaxLaw.CodeConstructionLaw
