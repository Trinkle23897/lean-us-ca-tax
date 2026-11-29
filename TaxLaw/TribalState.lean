import TaxLaw.TaxDeduction
namespace TaxLaw.Tribal
open Lean
open SALT
/-! Indications here are determinations by the Secretary AFTER
    consultation with Interior. A claimed affiliation is insufficient.
    The model makes no assertion about sovereign powers. -/
inductive Government where
  | native (alaska : Bool) (governmentalFunctionsDetermined : Option Bool)
  | subdivision (parentQualified substantialDelegationDetermined : Option Bool)
  | other
  deriving DecidableEq,Repr,FromJson,ToJson

def resolved : Government → Option Bool
  | .native _ b => b
  | .subdivision a b =>
    if a == some false || b == some false then some false
    else if a == some true && b == some true then some true else none
  | .other => some false

theorem delegated (g d : Option Bool) :
    resolved (.subdivision g d) = some true ↔ g = some true ∧ d = some true := by
  simp only [resolved,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq]; grind

def authority (g : Government) :=
  (resolved g).map fun yes => if yes then Authority.qualifiedTribe7871 else .other

theorem tax_164 (g : Government) (h : resolved g = some true) (kind : PaymentKind)
    (indiv business elective : Bool) (purchase : Option Bool) :
    (authority g).map (fun a => classify a kind indiv business elective purchase) =
      some (classify .statePossessionSubdivisionDC kind indiv business elective purchase) := by
  simp [authority,h,classify]

inductive FunctionTest where
  | noncustomary | customary (establishedEssential : Bool)
  deriving Repr,DecidableEq,FromJson,ToJson

def essential : FunctionTest → Bool
  | .noncustomary => false | .customary e => e

inductive Reference where
  | contribution170 | estate2055 | estate2106a2 | gift2522
  | chapter31 | chapter32 | chapter33B | chapter36D
  | taxes164 | bond103 | university511a2B
  | health105e | annuity403b1Aii | discount454b2
  | chapter41 | chapter42A | other
  deriving Repr,DecidableEq,ToJson,FromJson

def excise : Reference → Bool
  | .chapter31 | .chapter32 | .chapter33B | .chapter36D => true
  | _ => false

inductive Action where
  | treatAsStateForThisPurpose | noEquivalenceHere | applySpecialBondRules | review
  deriving Repr,DecidableEq,ToJson

structure Inquiry where
  issuer : Government
  purpose : Reference
  similarStateRequirementsMet : Bool
  task : FunctionTest
  deriving Repr,FromJson,ToJson

def inquiry (x : Inquiry) : Action :=
  if x.purpose == .other then .noEquivalenceHere else
  match resolved x.issuer with
  | none => .review
  | some false => .noEquivalenceHere
  | some true =>
    if x.purpose == .bond103 then .applySpecialBondRules else
    if excise x.purpose && !(x.similarStateRequirementsMet && essential x.task)
      then .noEquivalenceHere else .treatAsStateForThisPurpose

theorem covered_purposes (x : Inquiry) :
    inquiry x = .treatAsStateForThisPurpose ↔ resolved x.issuer = some true ∧
      x.purpose ≠ .other ∧ x.purpose ≠ .bond103 ∧
      (excise x.purpose → x.similarStateRequirementsMet ∧ essential x.task) := by
  unfold inquiry; grind

theorem not_customary (g : Government) (known : resolved g = some true) (r : Reference)
    (fuel : excise r) (similar : Bool) :
    inquiry ⟨g,r,similar,.noncustomary⟩ = .noEquivalenceHere ∧
    inquiry ⟨g,.taxes164,similar,.noncustomary⟩ = .treatAsStateForThisPurpose := by
  cases r <;> simp_all [inquiry,excise,essential]

theorem no_extra_powers (d : Option Bool) (met : Bool) (f : FunctionTest) :
    inquiry ⟨.native true d,.other,met,f⟩ = .noEquivalenceHere ∧
    (d = none → inquiry ⟨.native true d,.taxes164,met,f⟩ = .review) := by
  simp [inquiry,resolved]; grind
end TaxLaw.Tribal
