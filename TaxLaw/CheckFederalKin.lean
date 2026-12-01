import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalSupport

namespace TaxLaw.CheckFederalKin
open Lean StatutoryCheck

open OrdinaryBase PersonalCredit CheckFederalSupport
open California (Date)

inductive Country where
  | citizen | national | residentUS | residentCanadaOrMexico | other
  deriving Repr, DecidableEq, ToJson, FromJson

inductive OtherReturn where
  | noneRequiredOrFiled | noDutyRefundOnly | otherwise
  deriving Repr, DecidableEq, ToJson, FromJson

structure Person where
  born : Date
  deathIn2025 : Option Date
  country : Country
  jointReturn : Joint152
  disabilityDuringCalendarYear : Disability
  disabilityDuringFilerYear : Disability
  study : Study
  ordinaryGrossCents : Nat
  workshopsCents : List Workshop
  deriving Repr, ToJson, FromJson

-- Rev. Rul. 2003-72 uses the birthday itself for children.
def completedYears (born atDate : Date) :=
  atDate.year - born.year - (if 100*atDate.month+atDate.day < 100*born.month+born.day then 1 else 0)

def age (q : Person) := completedYears q.born (q.deathIn2025.getD ⟨2025,12,31⟩)
def disability (q : Person) := permanent22 q.disabilityDuringCalendarYear

structure Absence where
  policePresumeNonfamilyAbduction : Bool
  stillMissingAtYearEnd : Bool
  daysBeforeInAbductionYear : Nat
  togetherBefore : Nat
  daysAfterReturnThisYear : Option Nat
  togetherAfter : Nat
  wasRelativeBefore : Bool
  deathDeterminationYear : Option Nat
  deriving Repr, ToJson, FromJson

structure Home where
  taxpayerBorn : Date
  jointSpouseBorn : Option Date
  linkToEither : Link
  qualifyingPeriodDays : Nat
  togetherDaysIncludingTemporaryAbsences : Nat
  memberAllYear : Bool
  violatesLocalLaw : Bool
  spouseAtAnyTimeIgnoring7703 : Bool
  adoptingFilerCitizenOrNational : Bool
  claimantsOfEitherFiler : List OtherReturn
  agiCents : Int
  support : Ledger
  absence : Option Absence
  deriving Repr, ToJson, FromJson

def shared (h : Home) : SharedHome :=
  ⟨h.memberAllYear && h.togetherDaysIncludingTemporaryAbsences == h.qualifyingPeriodDays,
    h.spouseAtAnyTimeIgnoring7703,h.violatesLocalLaw⟩

def nationality24 (q : Person) (h : Home) :=
  q.country == .citizen || q.country == .national || q.country == .residentUS ||
    (h.adoptingFilerCitizenOrNational && adopted152 h.linkToEither && lawfulMember (shared h))

def allowed (q : Person) (h : Home) :=
  !h.claimantsOfEitherFiler.contains .otherwise && q.jointReturn != .otherJoint &&
    (nationality24 q h || q.country == .residentCanadaOrMexico)

def admitted (q : Person) (h : Home) : Prop :=
  (q.country ≠ .other ∨ (h.adoptingFilerCitizenOrNational ∧
    (h.linkToEither = .childLine .adopted 0 ∨ h.linkToEither = .childLine .placedForAdoption 0) ∧
    h.memberAllYear ∧ h.togetherDaysIncludingTemporaryAbsences = h.qualifyingPeriodDays ∧
    h.violatesLocalLaw = false)) ∧
  q.jointReturn ≠ .otherJoint ∧ OtherReturn.otherwise ∉ h.claimantsOfEitherFiler

theorem admitted_exact (q : Person) (h : Home) : allowed q h = true ↔ admitted q h := by
  cases e : q.country <;>
    simp [admitted, allowed, nationality24, lawfulMember, shared, adopted152, e] <;> grind

def missing (q : Person) (h : Home) (p : Purpose152) : Bool × Bool :=
  match h.absence with
  | none => (false,false)
  | some m =>
    let gone := m.stillMissingAtYearEnd ||
      m.daysAfterReturnThisYear.any (fun n => 2*m.togetherAfter > n)
    let r := protection
      ⟨m.policePresumeNonfamilyAbduction,gone,2025,q.born.year+18,m.deathDeterminationYear,
       m.daysBeforeInAbductionYear,m.togetherBefore,m.wasRelativeBefore⟩ h.linkToEither p
    (r.1, r.2 && m.stillMissingAtYearEnd)

def parent (h : Home) :=
  h.linkToEither == .childLine .byBirth 0 || adopted152 h.linkToEither

def agePass (q : Person) (h : Home) :=
  let younger := h.taxpayerBorn.stamp < q.born.stamp ||
    h.jointSpouseBorn.any (fun a => a.stamp < q.born.stamp)
  qualifyingAge (age q) younger q.study q.disabilityDuringCalendarYear

def underAge (q : Person) (h : Home) : Prop :=
  disability q ∨
  ((h.taxpayerBorn.stamp < q.born.stamp ∨ ∃ b ∈ h.jointSpouseBorn, b.stamp < q.born.stamp) ∧
    (age q < 19 ∨ (5 ≤ (studyMonths q.study).length ∧ age q < 24)))

theorem age_exact (q : Person) (h : Home) : agePass q h = true ↔ underAge q h := by
  cases e : h.jointSpouseBorn <;>
    simp [underAge, agePass, qualifyingAge, disability, studying, e, and_comm]

def child (q : Person) (h : Home) (p : Purpose152) (transfer : Bool) :=
  basicChild h.linkToEither
    (transfer || (missing q h p).1 || 2*h.togetherDaysIncludingTemporaryAbsences > h.qualifyingPeriodDays)
    (agePass q h) (own h.support h.linkToEither q.study)
    (shares h.support h.linkToEither q.study).total q.jointReturn

def testsC (q : Person) (h : Home) (p : Purpose152) (t : Bool) : Prop :=
  (childLineOK h.linkToEither ∨ siblingOK h.linkToEither) ∧ underAge q h ∧
  (h.qualifyingPeriodDays < 2*h.togetherDaysIncludingTemporaryAbsences ∨ (missing q h p).1 ∨ t) ∧
  own h.support h.linkToEither q.study ≤ (shares h.support h.linkToEither q.study).total / 2 ∧
  q.jointReturn ≠ .otherJoint

theorem child_exact (q : Person) (h : Home) (p : Purpose152) (t : Bool) :
    child q h p t = true ↔ testsC q h p t := by
  simp [child, testsC, basicChild, linkQC, age_exact]
  grind

def possibleRelative (q : Person) (h : Home) :=
  linkQR h.linkToEither (shared h) &&
    gross q.ordinaryGrossCents q.disabilityDuringFilerYear q.workshopsCents < 520000

def testsD (q : Person) (h : Home) : Prop :=
  ((38 ≤ bloodQR h.linkToEither ∧ bloodQR h.linkToEither ≤ 44) ∨
    (h.memberAllYear ∧ h.togetherDaysIncludingTemporaryAbsences = h.qualifyingPeriodDays ∧
      ¬h.violatesLocalLaw ∧ ¬h.spouseAtAnyTimeIgnoring7703)) ∧
  q.ordinaryGrossCents + (q.workshopsCents.map (counted q.disabilityDuringFilerYear)).sum < 520000

theorem relative_exact (q : Person) (h : Home) : possibleRelative q h = true ↔ testsD q h := by
  simp [possibleRelative,testsD,linkQR,householdOnly,lawfulMember,shared,gross_exact,and_assoc]

structure Rival where
  household : Home
  filing : OtherReturn
  claimsUniformChildBenefit : Bool
  deriving Repr, ToJson, FromJson

def competes (q : Person) (p : Purpose152) (r : Rival) :=
  r.filing == .otherwise && child q r.household p false

-- AGI of the return, including both spouses on a joint return.
def outranks (h : Home) (r : Rival) : Option Bool :=
  let k := r.household
  let a := h.agiCents
  let b := k.agiCents
  if parent h then
    if parent k && r.claimsUniformChildBenefit then
      Kin.priority true a (.parentAgainstParent h.togetherDaysIncludingTemporaryAbsences
        k.togetherDaysIncludingTemporaryAbsences b)
    else some true
  else if parent k then some (!r.claimsUniformChildBenefit && a > b)
  else Kin.prefer a b

def superior (h : Home) (r : Rival) : Prop :=
  let k := r.household
  let higher := k.agiCents < h.agiCents
  let longer := h.togetherDaysIncludingTemporaryAbsences > k.togetherDaysIncludingTemporaryAbsences
  let same := h.togetherDaysIncludingTemporaryAbsences = k.togetherDaysIncludingTemporaryAbsences
  (parent h ∧ (¬parent k ∨ ¬r.claimsUniformChildBenefit ∨ longer ∨ (same ∧ higher))) ∨
  (¬parent h ∧ parent k ∧ ¬r.claimsUniformChildBenefit ∧ higher) ∨
  (¬parent h ∧ ¬parent k ∧ higher)

theorem priority_exact (h : Home) (r : Rival) : outranks h r = some true ↔ superior h r := by
  simp [outranks,superior,Kin.priority,Kin.prefer]
  grind

def validBirth (d : Date) := d.valid && d.year ≤ 2025
def validPerson (q : Person) :=
  validBirth q.born && q.deathIn2025.all (fun d => d.valid && d.year == 2025 && q.born.stamp ≤ d.stamp) &&
    (q.study.fullTimeAt170b1Aii ++ q.study.fullTimeInstitutionalFarmWithQualifyingSupervision).all
      (fun m => 1 ≤ m && m ≤ 12)

def validHome (h : Home) :=
  validBirth h.taxpayerBorn && h.jointSpouseBorn.all validBirth && h.qualifyingPeriodDays > 0 &&
    h.qualifyingPeriodDays ≤ 371 && h.togetherDaysIncludingTemporaryAbsences ≤ h.qualifyingPeriodDays &&
    h.absence.all (fun a => a.togetherBefore ≤ a.daysBeforeInAbductionYear &&
      a.daysAfterReturnThisYear.all (fun n => !a.stillMissingAtYearEnd && a.togetherAfter ≤ n))

def validRival (r : Rival) :=
  validHome r.household && (!r.claimsUniformChildBenefit || r.filing == .otherwise)

end TaxLaw.CheckFederalKin
