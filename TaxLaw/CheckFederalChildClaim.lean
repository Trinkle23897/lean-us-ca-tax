import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalDependence

namespace TaxLaw.CheckFederalChildClaim
open Lean StatutoryCheck

open CheckFederalKin CheckFederalDependence

inductive TimeIssued where | beforeDue | dueDay | afterDue
  deriving Repr, DecidableEq, ToJson, FromJson

inductive SSA where
  | citizen | unrestrictedWork | workWithDHS (current : Bool) | other
  deriving Repr, DecidableEq, ToJson, FromJson

-- Use the extended due date where applicable. The application flag
-- means the number was actually issued pursuant to that timely request.
inductive ID where
  | omitted | ssn (whenIssued : TimeIssued) (category : SSA)
  | itin (whenIssued : TimeIssued) (timelyRequest : Bool)
  | atin (whenIssued : TimeIssued) (timelyRequest : Bool)
  deriving Repr, DecidableEq, ToJson, FromJson

def timely (dependent : Bool) : ID → Bool
  | .omitted => false
  | .ssn t _ => t != .afterDue
  | .itin t a => t != .afterDue || a
  | .atin t a => dependent && (t != .afterDue || a)

def work : ID → Bool
  | .ssn .beforeDue a => a == .citizen || a == .unrestrictedWork || a == .workWithDHS true
  | _ => false

def canWork (n : ID) : Prop :=
  n = .ssn .beforeDue .citizen ∨ n = .ssn .beforeDue .unrestrictedWork ∨
  n = .ssn .beforeDue (.workWithDHS true)

theorem work_exact (n : ID) : work n = true ↔ canWork n := by
  cases n with
  | ssn whenIssued kind => cases whenIssued <;> simp [work,canWork,or_assoc]
  | _ => simp [work,canWork]

inductive Residence where
  | citizenResident | usNational | canadaOrMexico | india21 | korea (governmentEmployee : Bool)
  | otherNonresident
  deriving Repr, DecidableEq, ToJson, FromJson

inductive Territory where
  | ordinary | puertoRico | mirror (creditAllowedLocally : Bool)
  | samoa (approvedPlan : Option Bool) (eligibleForDistribution : Bool)
  deriving Repr, DecidableEq, ToJson, FromJson

def payrollForAnyCount : Territory → Bool
  | .puertoRico | .samoa (some false) _ => true
  | _ => false

def paidByTerritory : Territory → Bool
  | .mirror b | .samoa (some true) b => b
  | _ => false

structure PriorClaim where
  taxYearsAfterLatestFraud : Option Nat
  taxYearsAfterLatestRecklessOrIntentionalDisregard : Option Nat
  deniedOrReducedAfter2015OtherThanMathOrClerical : Bool
  readmittedAfterLastDenial : Bool
  required8862AndInformationProvided : Bool
  deriving Repr, ToJson, FromJson

def disallowed (x : PriorClaim) :=
  x.taxYearsAfterLatestFraud.any (fun n => 0 < n && n ≤ 10) ||
    x.taxYearsAfterLatestRecklessOrIntentionalDisregard.any (fun n => 0 < n && n ≤ 2) ||
    (x.deniedOrReducedAfter2015OtherThanMathOrClerical &&
      !x.readmittedAfterLastDenial && !x.required8862AndInformationProvided)

structure Filer where
  ownId : ID
  jointSpouseId : Option ID
  residence : Residence
  territory : Territory
  shortYear : Bool
  closedByDeath : Bool
  history : PriorClaim
  deriving Repr, ToJson, FromJson

def allowedFiler (x : Filer) :=
  timely false x.ownId && x.jointSpouseId.all (timely false) && !disallowed x.history &&
   (!x.shortYear || x.closedByDeath) && !paidByTerritory x.territory

def allowedClaims (x : Filer) : Prop :=
  (x.shortYear → x.closedByDeath) ∧ ¬paidByTerritory x.territory ∧
  (∀ n ∈ x.history.taxYearsAfterLatestFraud, n = 0 ∨ 10 < n) ∧
  (∀ n ∈ x.history.taxYearsAfterLatestRecklessOrIntentionalDisregard, n = 0 ∨ 2 < n) ∧
  (x.history.deniedOrReducedAfter2015OtherThanMathOrClerical →
    x.history.readmittedAfterLastDenial ∨ x.history.required8862AndInformationProvided) ∧
  timely false x.ownId ∧ ∀ n ∈ x.jointSpouseId, timely false n

theorem allowed_exact (x : Filer) : allowedFiler x = true ↔ allowedClaims x := by
  have over (p : Option Nat) (m : Nat) : p.any (fun n => 0 < n && n ≤ m) = false ↔ ∀ n ∈ p, n = 0 ∨ m < n := by
    cases p <;> simp
    omega
  simp [allowedFiler,allowedClaims,disallowed,Option.all_eq_true,over]
  grind

def eitherSSN (x : Filer) := work x.ownId || x.jointSpouseId.any work

structure Dependent where
  family : Family
  nameAndClaimListed : Bool
  idOnReturn : ID
  liveBirthRecordAttachedWithoutSSN : Bool
  livedWithFilerInUS : Bool
  deriving Repr, ToJson, FromJson

def residencePermits (r : Residence) (d : Dependent) :=
  match r with
  | .otherNonresident => false
  | .korea employee =>
    !employee && d.livedWithFilerInUS && OrdinaryBase.directChild d.family.home.linkToEither
  | _ => true

def infant (d : Dependent) :=
  d.family.subject.born.year == 2025 && d.family.subject.deathIn2025.isSome &&
    d.liveBirthRecordAttachedWithoutSSN && match d.idOnReturn with
      | .ssn .. => false
      | _ => true

def admittedChild (x : Filer) (d : Dependent) :=
  d.nameAndClaimListed && residencePermits x.residence d && nationality24 d.family.subject d.family.home &&
    (timely true d.idOnReturn || infant d)

def enhanced (x : Filer) (d : Dependent) (s : Status) :=
  s.isChild && age d.family.subject < 17 && eitherSSN x && (work d.idOnReturn || infant d)

def childAmount (x : Filer) (d : Dependent) (s : Status) : Prop :=
  s.isChild ∧ age d.family.subject ≤ 16 ∧ (canWork d.idOnReturn ∨ infant d) ∧
  (canWork x.ownId ∨ ∃ i ∈ x.jointSpouseId, canWork i)

theorem enhanced_exact (x : Filer) (d : Dependent) (s : Status) :
    enhanced x d s = true ↔ childAmount x d s := by
  cases e : x.jointSpouseId <;> simp [enhanced, childAmount,eitherSSN,work_exact,e] <;> grind

inductive Kind where | neither | qualifying | other
  deriving Repr, DecidableEq

def assignKind (x : Filer) (d : Dependent) (s : Status) : Kind :=
  if s == .notDependent then .neither else if enhanced x d s then .qualifying else .other

noncomputable def classification (x : Filer) (d : Dependent) (s : Status) : Kind := by
  classical
  exact if s = .notDependent then .neither
    else if childAmount x d s then .qualifying else .other

theorem allocation_exact (x : Filer) (d : Dependent) (s : Status) :
    assignKind x d s = classification x d s := by
  simp [classification,assignKind,←enhanced_exact]

def mustMatch := "请将 §152 家庭的联报配偶与本表署名配偶核对。"

def classify (x : Filer) (d : Dependent) : Except String Kind :=
  if !admittedChild x d then .ok .neither
  else if d.family.home.jointSpouseBorn.isSome != x.jointSpouseId.isSome then .error mustMatch
  else match CheckFederalDependence.run {d.family with purpose := .childCredit} with
    | .outside => .ok .neither
    | .needs m => .error m
    | .ordinary s | .special s => .ok (assignKind x d s)

def claimed (x : Filer) (d : Dependent) (y : Except String Kind) : Prop :=
  (¬admittedChild x d ∧ y = .ok .neither) ∨
  (admittedChild x d ∧
    ((d.family.home.jointSpouseBorn.isSome ≠ x.jointSpouseId.isSome ∧ y = .error mustMatch) ∨
     (d.family.home.jointSpouseBorn.isSome = x.jointSpouseId.isSome ∧
      ∃ answer, CheckFederalDependence.law {d.family with purpose := .childCredit} answer ∧
        match answer with
        | .outside => y = .ok .neither
        | .needs m => y = .error m
        | .ordinary s | .special s => y = .ok (classification x d s))))

theorem attribution_exact (x : Filer) (d : Dependent) (y : Except String Kind) :
    classify x d = y ↔ claimed x d y := by
  simp only [claimed, classify, ←CheckFederalDependence.agrees, ←allocation_exact]
  cases CheckFederalDependence.run {d.family with purpose := .childCredit} <;> simp <;> grind

structure Count where
  children : Nat
  other : Nat
  deriving Repr, DecidableEq, ToJson

def increment (s : Count) : Kind → Count
  | .neither => s
  | .qualifying => ⟨s.children+1,s.other⟩
  | .other => ⟨s.children,s.other+1⟩

def count (x : Filer) : List Dependent → Except String Count
  | [] => .ok ⟨0,0⟩
  | d::ds => match classify x d with
    | .error m => .error m
    | .ok k => (count x ds).map (fun s => increment s k)

def countLaw (x : Filer) : List Dependent → Except String Count → Prop
  | [], y => y = .ok ⟨0,0⟩
  | d::ds, y => (∃ m, claimed x d (.error m) ∧ y = .error m) ∨
    ∃ k, claimed x d (.ok k) ∧ ∃ rest, countLaw x ds rest ∧
      (match rest with
        | .error m => y = .error m
        | .ok z => y = .ok ⟨z.children + (if k = .qualifying then 1 else 0),
                              z.other + (if k = .other then 1 else 0)⟩)

theorem count_exact (x : Filer) (xs : List Dependent) (y : Except String Count) :
    count x xs = y ↔ countLaw x xs y := by
  induction xs generalizing y with
  | nil => simp [count,countLaw,eq_comm]
  | cons d xs ih =>
    simp only [count,countLaw,←attribution_exact,←ih]
    cases classify x d with
    | error m => simp [eq_comm]
    | ok k => cases count x xs <;> cases k <;> simp [Except.map,increment,eq_comm]

end TaxLaw.CheckFederalChildClaim
