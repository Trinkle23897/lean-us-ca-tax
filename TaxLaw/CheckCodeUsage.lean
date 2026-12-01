import TaxLaw.StatutoryCheck
import TaxLaw.CaliforniaDefinedTerms

namespace TaxLaw.CheckCodeUsage
open Lean StatutoryCheck CodeConstructionLaw

def given (holds exclusion : Bool) (result : E) : Judgment E :=
  if !holds then .unmet else if exclusion then .excepted else .enacted result

def express (p : Plan E) : String × List (Judgment E) :=
  (p.source, (decidePlan p).flatten)

def answer [DecidableEq E] (sectionNumber : String) (reading : String × List (Judgment E)) :
    Outcome (List (Judgment E)) :=
  if sectionNumber ≠ reading.1 then .needs "Use the question for this RTC section."
  else if Judgment.excepted ∈ reading.2 then .special reading.2
  else .ordinary reading.2

def vocabulary : WordUse → String × List (Judgment WordReading)
  | .writtenRecord recorded visual kind required english =>
    let duty := required && kind != .other
    ("8", [given (recorded && visual) false .recognizedWriting,
           given duty false .englishWritingRequired,
           given (english && duty && visual && recorded) false .formRequirementMet])
  | .sectionReference statute current named =>
    ("10", [given true statute.isSome (.sectionOf "RTC"),
            given statute.isSome false (.sectionOf (statute.getD "RTC")),
            given true named.isSome (.subdivisionOf current),
            given named.isSome false (.subdivisionOf (named.getD current))])
  | .tenseScope word time => ("11", [given (Construction.includesTense word time) false .included])
  | .genderScope word gender => ("12", [given (word == .masculine || word == gender) false .included])
  | .stateSpouse married rdp => ("12.2", [given (Construction.isSpouse married rdp) false .included])
  | .numberScope .. => ("13", [.enacted .included])
  | .cityScope city => ("14", [given (Construction.isCity city) false .included])
  | .countyScope entity => ("15", [given (Construction.isCounty entity) false .included])
  | .modalVerb word =>
    let v := Construction.mandatory word.toLower
    ("16", [given (v == some true) false .mandatory, given (v == some false) false .permissive])
  | .affirmedOath sworn affirmed written signed perjury =>
    ("17", [given (sworn || affirmed || (written && perjury && signed)) false .included])
  | .signedMark mark compliant => ("18", [given mark (!compliant) .markForSignatureOrSubscription])
  | .civilPerson d role =>
    let fiduciary := [.trustee,.bankruptcyTrustee,.receiver,.executor,.administrator,.assignee].contains role
    ("19",[given (role != .unlistedRole && !fiduciary) false .included,
           given (fiduciary && d == 2) false .included])
  | .stateController => ("21", [.enacted .stateController])
  | .localAuditor body _ => ("22", [given (body != .other) false .chiefAccountingOfficer])
  | .propertyAssessee assessed => ("23", [given assessed false .assessee])
  | .partnershipScope d role context =>
    ("28.5",[given (d == 1 && [.llc,.registeredLLP,.foreignLLP].contains role) context .included])

/-- Compare two readings of each word, including the source number, the
    separate elements of the writing requirement and both parts of §19. -/
theorem terms (u : WordUse) : vocabulary u = express (meanings u) := by
  have listed (r : CivilRole) :
      [.trustee,.bankruptcyTrustee,.receiver,.executor,.administrator,.assignee].contains r =
        listedFiduciary r := by cases r <;> decide
  cases u
  case sectionReference a b c => cases a <;> cases c <;> rfl
  case cityScope g => cases g <;> rfl
  case civilPerson d r =>
    simp only [vocabulary,listed]
    simp [express,meanings,decidePlan,clause,judge,given]
    grind
  case localAuditor g j =>
    cases g <;> rfl
  all_goals
    simp [vocabulary,express,meanings,sentence,decidePlan,clause,judge,given,
      Construction.includesTense, Construction.isSpouse,Construction.mandatory,
      Construction.isCounty, addedPartnership] <;> grind

def wordLaw (k : String) (x : WordUse) (y : Outcome (List (Judgment WordReading))) : Prop :=
  y = answer k (express (meanings x))

theorem word_agrees (k : String) (x : WordUse) (y) :
    answer k (vocabulary x) = y ↔ wordLaw k x y := by rw [terms]; exact eq_comm

def word (k : String) (sample : WordUse) : Rule :=
  rule (wordLaw k) (fun x => answer k (vocabulary x)) (word_agrees k) sample

structure Signing where
  mark : Bool
  signerCannotWrite : Bool
  nameWrittenNearbyBySubscribingWitness : Bool
  subscribingWitnessCount : Nat
  acknowledgmentOrSwornStatement : Bool
  deriving Repr, ToJson, FromJson

def proper (x : Signing) :=
  x.signerCannotWrite && x.nameWrittenNearbyBySubscribingWitness &&
    x.subscribingWitnessCount ≥ (if x.acknowledgmentOrSwornStatement then 2 else 1)

def CivilCode14 (x : Signing) : Prop :=
  x.signerCannotWrite ∧ x.nameWrittenNearbyBySubscribingWitness ∧
    0 < x.subscribingWitnessCount ∧
    (x.acknowledgmentOrSwornStatement → 2 ≤ x.subscribingWitnessCount)

theorem witness_count (x : Signing) : proper x ↔ CivilCode14 x := by
  cases h : x.acknowledgmentOrSwornStatement <;> simp [proper,CivilCode14,h] <;> grind

def signature (x : Signing) := answer "18" (vocabulary (.signedMark x.mark (proper x)))

def Signature (x : Signing) (y : Outcome (List (Judgment WordReading))) : Prop :=
  (¬x.mark ∧ y = .ordinary [.unmet]) ∨
  (x.mark ∧ CivilCode14 x ∧ y = .ordinary [.enacted .markForSignatureOrSubscription]) ∨
  (x.mark ∧ ¬CivilCode14 x ∧ y = .special [.excepted])

theorem signature_agrees (x : Signing) (y) : signature x = y ↔ Signature x y := by
  cases h : proper x <;> cases m : x.mark <;>
    simp [Signature,signature,answer,vocabulary,given,← witness_count,h,m,eq_comm]

def mark : Rule := rule Signature signature signature_agrees ⟨true,true,true,1,true⟩

end TaxLaw.CheckCodeUsage
