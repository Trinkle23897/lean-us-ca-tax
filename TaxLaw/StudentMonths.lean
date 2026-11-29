import TaxLaw.RelatedPerson
namespace TaxLaw.OrdinaryBase
open Lean
structure Disability where
  duringRelevantYear : Bool
  medicalImpairmentPreventsSubstantialGainfulActivity : Bool
  expectedDeath : Bool
  actualOrExpectedContinuousMonths : Nat
  proofAsRequired : Bool
  deriving Repr,ToJson,FromJson
def permanent22 (d : Disability) :=
  d.duringRelevantYear && d.medicalImpairmentPreventsSubstantialGainfulActivity &&
  (d.expectedDeath || d.actualOrExpectedContinuousMonths ≥ 12) && d.proofAsRequired

structure Study where
  fullTimeAt170b1Aii : List Nat
  fullTimeInstitutionalFarmWithQualifyingSupervision : List Nat
  deriving Repr,ToJson,FromJson
def studyMonths (x : Study) :=
  (List.range' 1 12).filter fun i =>
    i ∈ x.fullTimeAt170b1Aii || i ∈ x.fullTimeInstitutionalFarmWithQualifyingSupervision
def studying (x : Study) := decide (5 ≤ (studyMonths x).length)
theorem courses_not_months (s : Study) (i : Nat) :
    (studyMonths s).Nodup ∧ (i ∈ studyMonths s ↔ 1 ≤ i ∧ i ≤ 12 ∧
      (i ∈ s.fullTimeAt170b1Aii ∨ i ∈ s.fullTimeInstitutionalFarmWithQualifyingSupervision)) := by
  constructor
  · exact List.Sublist.nodup List.filter_sublist (by decide)
  simp [studyMonths,List.mem_range']
  constructor
  · rintro ⟨⟨j,hj,h⟩,e⟩;exact ⟨by omega,by omega,e⟩
  · rintro ⟨a,b,e⟩;exact ⟨⟨i-1,by omega,by omega⟩,e⟩

def qualifyingAge (age : Nat) (youngerThanEither : Bool) (s : Study) (d : Disability) :=
  permanent22 d || (youngerThanEither && (age < 19 || (age < 24 && studying s)))

theorem age_boundaries (s : Study) (d : Disability) (n : Nat) (young : Bool) :
    (permanent22 d → qualifyingAge n young s d) ∧
    (!permanent22 d → (qualifyingAge n young s d ↔ young ∧
       (n < 19 ∨ (n < 24 ∧ 5 ≤ (studyMonths s).length)))) ∧
    (!d.proofAsRequired → !permanent22 d) := by
  simp [qualifyingAge,studying,permanent22]; grind
theorem verified_filer_age (p : Kin.Candidate) (older : Nat) (s : Study) (d : Disability)
    (h : p.permanentlyTotallyDisabled = permanent22 d)
    (m : p.studentMonths = (studyMonths s).length) :
    Kin.ageTest older p = qualifyingAge (Kin.age p.born) (p.born.stamp > older) s d := by
  simp [Kin.ageTest,qualifyingAge,h,m,studying]

-- Separate from the student's §117 gross income.
def scholarshipSupport (x : Link) (s : Study) (eligibleScholarship : Nat) :=
  if directChild x && studying s then 0 else eligibleScholarship
theorem support_only (s : Study) (v : Nat) (x : Link) (student : studying s) :
    (directChild x → scholarshipSupport x s v = 0) ∧
    scholarshipSupport (.childLine .byBirth 1) s v = v := by
  simp [scholarshipSupport,student]; exact ⟨by grind, by simp [directChild]⟩
end TaxLaw.OrdinaryBase
