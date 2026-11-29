import TaxLaw.EarnedIndex
namespace TaxLaw.FilingCredit
open Lean
open TaxCode.Individual

-- This role decision also accepts records outside Kin. In particular
-- it can distinguish a dependent from a person who cannot be counted
-- under §24(c)(2), and §32 QC status from table count.
inductive Period where
  | full | closedOnDeath | otherShort
  deriving Repr, ToJson, FromJson, DecidableEq

inductive Statement where
  | complete | approvedEICAlternative | missing
  deriving Repr, ToJson, FromJson, DecidableEq

structure ChildFacts where
  dependent152 : Bool
  qualifyingChild152IncludingAnyRelease : Bool
  citizenNationalOrUSResidentOrEligibleAdoption : Bool
  age : Nat
  qc152ApartFromSupportAndReleaseAndPlace : Bool
  marriedAtYearEnd : Bool
  wouldBeDependentButForRelease : Bool
  cohabitationTestInUS : Bool
  cohabitationTestInCalifornia : Bool
  id : Number
  nameIdentificationOn8812 : Bool
  nameAgeIdentification32 : Statement
  listed3514 : Bool
  bornAliveDiedSameYearAndProofAttached : Bool
  deriving FromJson, ToJson, Repr

structure Roles where
  for24 : Bool
  forODC : Bool
  eligibleChild32 : Bool
  countsInFederalTable : Bool
  countsInStateTable : Bool
  youngInState : Bool
  deriving DecidableEq, Repr, ToJson

def commonEIC (c : ChildFacts) :=
  c.qc152ApartFromSupportAndReleaseAndPlace &&
  (!c.marriedAtYearEnd || c.dependent152 || c.wouldBeDependentButForRelease)

-- Identification exception from the 2025 forms. Requires actual
-- birth, death, return entries and proof. Does not waive dependency.
def deceased (c : ChildFacts) :=
  c.age == 0 && c.bornAliveDiedSameYearAndProofAttached && c.id == .noTimelyNumber

def roles (c : ChildFacts) (head : Number) (spouse : Option Number) : Roles :=
  let listed := c.nameIdentificationOn8812 && c.dependent152 &&
    c.citizenNationalOrUSResidentOrEligibleAdoption
  let child := listed && c.qualifyingChild152IncludingAnyRelease && c.age < 17 &&
    (c.id.strictWork || deceased c) && ctcFiler head spouse
  let other := !child && listed && (c.id.dependentTIN || deceased c) && odcFiler head spouse
  let qc := commonEIC c && c.cohabitationTestInUS
  let counted := qc && c.nameAgeIdentification32 != .missing && (c.id.work || deceased c)
  let state := commonEIC c && c.cohabitationTestInCalifornia && c.listed3514 &&
    (c.id.state || deceased c)
  ⟨child,other,qc,counted,state,state && c.age < 6⟩

theorem no_double_credit (c : ChildFacts) (h : Number) (s : Option Number) :
    let r := roles c h s
    r.for24 = true → r.forODC = false := by
  dsimp only [roles]; intro t; rw [t]; rfl

theorem married_without_dependency (c : ChildFacts) (h : Number) (s : Option Number)
    (m : c.marriedAtYearEnd) (no : c.dependent152 = false) (noRelease : c.wouldBeDependentButForRelease = false) :
    let r := roles c h s
    r.eligibleChild32 = false ∧ r.countsInFederalTable = false ∧ r.countsInStateTable = false := by
  simp [roles,commonEIC,m,no,noRelease]

theorem atin_not_for_eic (c : ChildFacts) (h : Number) (s : Option Number) (adoption : c.id = .timely .atin) :
    let r := roles c h s
    r.for24 = false ∧ r.countsInFederalTable = false ∧ r.youngInState = false ∧
      (r.forODC ↔ c.nameIdentificationOn8812 ∧ c.dependent152 ∧
        c.citizenNationalOrUSResidentOrEligibleAdoption ∧ odcFiler h s) := by
  simp [roles,adoption,deceased,Number.strictWork,Number.dependentTIN,Number.work,
    Number.state,Kin.Identification.works32,Kin.Identification.accepted3514,and_assoc]

theorem two_age_tests (c : ChildFacts) (h : Number) (s : Option Number) :
    ((roles c h s).for24 → c.age < 17) ∧ ((roles c h s).youngInState → c.age < 6) := by
  simp only [roles,Bool.and_eq_true,decide_eq_true_eq]
  grind

theorem omission_of_id32 (c : ChildFacts) (h : Number) (s : Option Number)
    (missing : c.nameAgeIdentification32 = .missing) :
    (roles c h s).countsInFederalTable = false ∧
      (roles c h s).eligibleChild32 = (commonEIC c && c.cohabitationTestInUS) := by
  simp [roles,missing]

inductive USOrder where
  | none | definite (days : Nat) | indefinite
  deriving Repr, FromJson, ToJson, DecidableEq

def extended : USOrder → Bool
  | .none => false
  | .definite days => days > 90
  | .indefinite => true

-- Days must be disjoint, including periods otherwise counted (e.g.,
-- temporary absences). The term of the ORDER need not equal days abroad.
def serviceDays (inside : Nat) (order : USOrder) (overseasOnActiveDuty : Nat) :=
  inside + useAll (extended order) overseasOnActiveDuty

theorem duty_days (i n : Nat) :
    serviceDays i (.definite 90) n = i ∧ serviceDays i (.definite 91) n = i+n ∧
      serviceDays i .indefinite n = i+n := by simp [serviceDays,useAll,extended]

structure Gate where
  period : Period
  taxpayerChildOfAnother : Bool
  claimableDependent : Bool
  election911 : Bool
  nraAnyPartOfYear : Bool
  treatedResident6013gOrH : Bool
  married7703a : Bool
  joint : Bool
  apart : Kin.LivingApart
  qcBeforeIdentification : Nat
  filerOrJointSpouseAgeTest : Bool
  requiredPrincipalAbodeTest : Bool
  allFilerNumbersReported32 : Bool
  barred32 : Bool
  deriving FromJson, ToJson, Repr

def separated (x : Gate) :=
  !x.joint && x.married7703a && x.qcBeforeIdentification > 0 && x.apart != .noException
def basicEligible (x : Gate) :=
  x.qcBeforeIdentification > 0 ||
    (x.requiredPrincipalAbodeTest && x.filerOrJointSpouseAgeTest && !x.claimableDependent)
def filingEligible (x : Gate) :=
  x.period != .otherShort && !x.barred32 && !x.taxpayerChildOfAnother && !x.election911 &&
    (!x.nraAnyPartOfYear || x.treatedResident6013gOrH) && x.allFilerNumbersReported32 &&
    (!x.married7703a || x.joint || separated x) && basicEligible x

theorem separated_requirements (x : Gate) (m : x.married7703a) (s : x.joint = false)
    (yes : filingEligible x) :
    0 < x.qcBeforeIdentification ∧
    (x.apart = .lastSixMonths ∨ x.apart = .qualifyingAgreementAndSeparateAtYearEnd) := by
  have apart : separated x = true := by
    simp only [filingEligible,m,s,Bool.not_true,Bool.false_or,Bool.and_eq_true] at yes
    exact yes.1.2
  cases a : x.apart <;> simp_all [separated]

theorem self_only_conditions (x : Gate) (absent : x.qcBeforeIdentification = 0) :
    basicEligible x = true ↔
      x.requiredPrincipalAbodeTest ∧ x.filerOrJointSpouseAgeTest ∧ !x.claimableDependent := by
  simp [basicEligible,absent,and_assoc]

theorem actor_exclusions (x : Gate) :
    filingEligible x = true → x.period ≠ .otherShort ∧ ¬x.barred32 ∧
    ¬x.taxpayerChildOfAnother ∧ ¬x.election911 ∧
    (x.nraAnyPartOfYear → x.treatedResident6013gOrH) ∧ x.allFilerNumbersReported32 := by
  simp [filingEligible]; grind

structure PersonQuery where
  head : Number
  joint : Option Number
  record : ChildFacts
  deriving FromJson, ToJson, Repr

def classify (q : PersonQuery) : Except String Roles := do
  let c := q.record
  if (c.cohabitationTestInCalifornia && !c.cohabitationTestInUS) ||
      (c.bornAliveDiedSameYearAndProofAttached && c.age != 0) ||
      (c.listed3514 && c.id == .timelyITINRequestGrantedAfterDeadline) then
    throw "Reconcile child residence and birth/death dates, and obtain FTB timing determination"
  return roles c q.head q.joint

def identification (kind : Number) : PersonQuery :=
  ⟨.timely .employmentSSN,none,⟨true,true,true,5,true,false,false,true,true,kind,true,.complete,true,false⟩⟩
def birthAndDeath (document : Bool) : PersonQuery :=
  let q := identification .noTimelyNumber
  {q with record := {q.record with age := 0,bornAliveDiedSameYearAndProofAttached := document}}

theorem infant_document :
    (classify (birthAndDeath true)).toOption = some ⟨true,false,true,true,true,true⟩ ∧
    (classify (birthAndDeath false)).toOption = some ⟨false,false,true,false,false,false⟩ := by decide
end TaxLaw.FilingCredit
