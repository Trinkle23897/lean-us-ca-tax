import TaxLaw.CareProof
import TaxLaw.HousingCredit
namespace TaxLaw.JointCondition
open Lean
open PersonalCredit
-- These are metadata only. Do not supply document numbers, copies,
-- names or dates of birth. All dates are relative to the filing.
inductive Paper where
  | passport | photoUSCIS | stateDeptVisa | driverUS | militaryUS | foreignDriver | foreignMilitary
  | nationalID | stateIssuedUS | foreignVoter | birth | medical | school
  deriving Repr, ToJson, FromJson, DecidableEq

structure EvidenceItem where
  title : Paper
  requiredInformationFormatAndCopyConfirmed : Bool
  currentWhenSubmitted : Bool
  containsPhoto : Bool
  issuedAbroad : Bool
  careOrTermWithinTwelveMonths : Bool
  deriving Repr, ToJson, FromJson

structure NoID where
  ineligibleSSNandITIN : Bool
  residentCanadaOrMexico : Bool
  signedByFilerFormForYearAndDependentNoIdEntry : Bool
  furtherCertificationsMetIfRequested : Bool
  ageAtTest : Nat
  student : Bool
  evidence : List EvidenceItem
  deriving Repr, ToJson, FromJson

def goodDocument (p : NoID) (d : EvidenceItem) :=
  d.requiredInformationFormatAndCopyConfirmed && (d.currentWhenSubmitted || d.title == .birth) &&
  match d.title with
  | .medical => p.ageAtTest < 6 && d.careOrTermWithinTwelveMonths
  | .school => p.ageAtTest < 24 && p.student && d.careOrTermWithinTwelveMonths
  | .nationalID | .photoUSCIS => d.containsPhoto
  | _ => true

def foreignStatus (d : EvidenceItem) :=
  match d.title with
  | .driverUS | .militaryUS | .foreignDriver | .stateIssuedUS => false
  | .birth | .medical | .school => d.issuedAbroad
  | _ => true

def supplied (p : NoID) := p.evidence.filter (goodDocument p)
def has (p : NoID) (t : Paper) := (supplied p).any (fun x => x.title == t)
def photoExempt (p : NoID) := p.ageAtTest < 14 || (p.student && p.ageAtTest < 18)
def form3568 (p : NoID) :=
  let items := supplied p
  p.ineligibleSSNandITIN && p.residentCanadaOrMexico &&
    p.signedByFilerFormForYearAndDependentNoIdEntry && p.furtherCertificationsMetIfRequested &&
    (photoExempt p || items.any EvidenceItem.containsPhoto) &&
    (has p .passport || ((items.map EvidenceItem.title).eraseDups.length ≥ 2 &&
      (p.ageAtTest ≥ 18 || has p .birth) && items.any foreignStatus))

theorem document_requirements (p : NoID) (pass : form3568 p) (no : has p .passport = false) :
    p.ineligibleSSNandITIN ∧ p.residentCanadaOrMexico ∧
    (p.ageAtTest < 18 → has p .birth) ∧
    (p.ageAtTest ≥ 18 → ∃ d ∈ supplied p, d.containsPhoto) ∧
    (∃ d ∈ supplied p, foreignStatus d) := by
  simp [form3568,photoExempt,no] at pass
  grind

theorem proof_expiry (p : NoID) (d : EvidenceItem) (usable : goodDocument p d) :
    (d.title = .school → p.ageAtTest < 24 ∧ p.student ∧ d.careOrTermWithinTwelveMonths) ∧
    (d.title = .medical → p.ageAtTest < 6 ∧ d.careOrTermWithinTwelveMonths) ∧
    (d.currentWhenSubmitted = false → d.title = .birth) := by
  cases h : d.title <;> simp [goodDocument,h] at * <;> grind

inductive Identification where
  | proper6109
  | alternate (metadata : NoID)
  | childBornAndDied2025 (noSSNorITINdiedEntry recordsOfLiveBirthAttached : Bool)
  | blank
  deriving Repr, ToJson, FromJson

def ordinary : Identification → Bool
  | .proper6109 => true
  | _ => false

def alternative : Identification → Bool
  | .alternate p => form3568 p
  | _ => false

def birthException : Identification → Bool
  | .childBornAndDied2025 q r => q && r
  | _ => false

def accepted (p : Identification) :=
  ordinary p || alternative p || birthException p

-- The special instructions for a child born alive and dying in
-- 2025 are separate from the ordinary statutory ID test.
theorem dependent_documents (p : Identification) :
    accepted p = false ↔ !birthException p ∧
      preview dependentID [(7,ordinary p),(8,alternative p)] = some .trueOnly := by
  apply_list dependentID
  simp [accepted]; grind

def sectionRule (y : Nat) (d : Id6109) :=
  if y < 2015 then none
  else if y < 2018 then some (match d with | .correct => true | _ => false)
  else some (usable d)

def reviewPeriod (omittedNumber : Bool) (s19306 s19307 s19308 s19311 : Nat) :=
  (omittedNumber,max (max s19306 s19307) (max s19308 s19311))

theorem prior_documentation (y a b c d : Nat) :
    (2015 ≤ y → y < 2018 → sectionRule y (.ineligibleAlternative true) = some false) ∧
    (2018 ≤ y → sectionRule y (.ineligibleAlternative true) = some true) ∧
    (reviewPeriod true a b c d).1 ∧
    (∀ filing, filing ≤ (reviewPeriod true a b c d).2 ↔
       filing ≤ a ∨ filing ≤ b ∨ filing ≤ c ∨ filing ≤ d) := by
  simp [sectionRule,reviewPeriod,usable]; grind
end TaxLaw.JointCondition
