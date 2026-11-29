import TaxLaw.RuleApplication
import TaxLaw.DependentCare
namespace TaxLaw.JointCondition
open Lean
open PersonalCredit
open TaxCode.Individual (Filing)
open California (Date)
structure Marital where
  marriedAtYearEnd : Bool
  decreeDivorceOrSeparateMaintenance : Bool
  separateReturn : Bool
  maintainsHomeAndQualifyingPersonThereMoreThanHalf : Bool
  paidHousehold : Nat
  costsHousehold : Nat
  spouseAbsentLastSixMonths : Bool
  deriving Repr, FromJson, ToJson

def paysHome (x : Marital) :=
  x.marriedAtYearEnd && x.separateReturn && x.maintainsHomeAndQualifyingPersonThereMoreThanHalf &&
    2*x.paidHousehold > x.costsHousehold

def singleForCare (x : Marital) := !x.marriedAtYearEnd || x.decreeDivorceOrSeparateMaintenance ||
  (paysHome x && x.spouseAbsentLastSixMonths)

def code2441 (f : Filing) (x : Marital) : Filing :=
  if singleForCare x then .single else if f == .mfj then .mfj else .mfs

theorem separate_test (m : Marital) (f : Filing) :
    (singleForCare m ↔ !m.marriedAtYearEnd ∨ m.decreeDivorceOrSeparateMaintenance ∨
      preview separateCarer [(38,paysHome m),(41,m.spouseAbsentLastSixMonths)] = some .trueOnly) ∧
    (m.paidHousehold*2 = m.costsHousehold → paysHome m = false) ∧
    (code2441 f m ≠ .mfs ↔ singleForCare m ∨ f = .mfj) := by
  apply_list separateCarer
  simp [singleForCare,code2441,paysHome]; grind

structure Parents where
  neverMarriedEachOther : Bool
  apartFinalSixMonths : Bool
  totalSupport : Nat
  supportFromBoth : Nat
  jointOrEitherCustodyOverHalfYear : Bool
  taxpayerHasLongerCustody : Bool
  wouldQualifyIfSupportAttributed : Bool
  deriving Repr, FromJson, ToJson

def assignedSupport (p : Parents) :=
  p.neverMarriedEachOther && p.apartFinalSixMonths && p.supportFromBoth*2 > p.totalSupport &&
    p.jointOrEitherCustodyOverHalfYear && p.taxpayerHasLongerCustody

theorem state_custody (p : Parents) :
    (assignedSupport p ↔ p.neverMarriedEachOther ∧ p.apartFinalSixMonths ∧
     p.supportFromBoth*2 > p.totalSupport ∧ p.jointOrEitherCustodyOverHalfYear ∧ p.taxpayerHasLongerCustody) ∧
    (p.supportFromBoth*2 = p.totalSupport → assignedSupport p = false) := by
  simp [assignedSupport]; grind

-- No personal identifiers, only the outcome of the documentation test.
structure Recipient where
  born : Date
  taxpayerSpouse : Bool
  qualifyingChild152a1 : Bool
  dependentIgnoring152b1b2d1B : Bool
  halfYearAbodeWithTaxpayer : Bool
  lawfulRelationshipAllYear : Bool
  incapableOfSelfCareAllYear : Bool
  custodialWhen152eApplies : Option Bool
  caSpecialChild152f1 : Option Parents
  properTINOnCareReturn : Bool
  deriving Repr, FromJson, ToJson

inductive Kind where
  | none | young | incapable
  deriving ToJson, Repr, DecidableEq

def kind (ca : Bool) (p : Recipient) (onDate : Date) :=
  let under13 := onDate.stamp < (ISO.afterMonths p.born 156).stamp
  let custody := p.custodialWhen152eApplies
  let supported := ca && p.caSpecialChild152f1.any (fun f =>
    assignedSupport f && f.wouldQualifyIfSupportAttributed)
  if onDate.stamp < p.born.stamp || !p.lawfulRelationshipAllYear || custody == some false then Kind.none
  else if under13 && (p.qualifyingChild152a1 || custody == some true || supported) then .young
  else if p.incapableOfSelfCareAllYear && (custody == some true ||
    (p.halfYearAbodeWithTaxpayer && (p.taxpayerSpouse || p.dependentIgnoring152b1b2d1B || supported)))
    then .incapable else .none

theorem custodial_right (p : Recipient) (ca : Bool) (d : Date)
    (alreadyBorn : p.born.stamp ≤ d.stamp) (legal : p.lawfulRelationshipAllYear)
    (h : preview custodial [(44,p.custodialWhen152eApplies.isSome),
      (45,d.stamp < (ISO.afterMonths p.born 156).stamp || p.incapableOfSelfCareAllYear)] = some .trueOnly) :
    kind ca p d ≠ .none ↔ p.custodialWhen152eApplies = some true := by
  revert h
  apply_list custodial
  cases m : p.custodialWhen152eApplies with
  | none => simp
  | some b => cases b <;> simp [kind,legal,m]; grind

theorem birthday (ca : Bool) (p : Recipient) (d : Date) :
    (kind ca p d = .young → p.born.stamp ≤ d.stamp ∧ d.stamp < (ISO.afterMonths p.born 156).stamp) ∧
    (kind ca p d = .incapable → p.incapableOfSelfCareAllYear ∧
      (p.halfYearAbodeWithTaxpayer ∨ p.custodialWhen152eApplies = some true)) ∧
    (¬p.lawfulRelationshipAllYear → kind ca p d = .none) := by unfold kind; grind
end TaxLaw.JointCondition
