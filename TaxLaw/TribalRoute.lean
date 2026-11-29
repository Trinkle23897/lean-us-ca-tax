import TaxLaw.TribalDevelopment
namespace TaxLaw.Tribal
open Lean
-- Additional compliance is externally established. False means the
-- requirement has failed. Unknown facts must keep the review flag.
structure Financing where
  government : Government
  obligation : Alt.Bond
  functionUse : FunctionTest
  substantiallyAllForFunction : Bool
  factory : Option Factory
  development : Option Designation
  applicable147 : Bool
  identityUseAndRemainingBondFactsReviewed : Bool
  priorTests : List TestingYear
  deriving Repr,ToJson,FromJson

inductive Route where
  | review | notEligibleIssuer | development | publicEssential
  | specialPublic | specialPrivate | barred
  deriving Repr,DecidableEq,ToJson

def publicUse (x : Financing) :=
  !Alt.isPrivate x.obligation.uses && x.substantiallyAllForFunction && essential x.functionUse

def development (x : Financing) :=
  x.development.any (fun d => approved d x.obligation x.applicable147)

def special (x : Financing) :=
  match x.factory with
  | none => some false
  | some f => qualifiedManufacturing x.government x.obligation f

def route (x : Financing) : Route :=
  if !x.identityUseAndRemainingBondFactsReviewed then .review else
  match resolved x.government with
  | none => .review
  | some false => .notEligibleIssuer
  | some true =>
    if development x then .development else
    match special x with
    | none => .review
    | some true => if publicUse x then .specialPublic else .specialPrivate
    | some false => if publicUse x then .publicEssential else .barred

def treatedPrivate (x : Financing) :=
  route x == .specialPrivate || Alt.isPrivate x.obligation.uses

def treatedSmall (x : Financing) := route x == .specialPublic || route x == .specialPrivate

def section146Inapplicable (x : Financing) := treatedSmall x || route x == .development

theorem overriding (x : Financing) (ok : x.identityUseAndRemainingBondFactsReviewed)
    (tribal : resolved x.government = some true) :
    route x = .development ↔ development x := by simp [route,ok,tribal]; grind

theorem no_automatic_exemption (x : Financing)
    (ok : x.identityUseAndRemainingBondFactsReviewed) (tribal : resolved x.government = some true)
    (notTed : development x = false) (notFactory : special x = some false) :
    route x = .publicEssential ↔ ¬Alt.isPrivate x.obligation.uses ∧
      x.substantiallyAllForFunction ∧ essential x.functionUse := by
  simp [route,ok,tribal,notTed,notFactory,publicUse]

theorem qualified_route (x : Financing) (f : Factory)
    (ok : x.identityUseAndRemainingBondFactsReviewed)
    (tribal : resolved x.government = some true) (noTED : development x = false)
    (source : x.factory = some f) (checked : proper x.obligation.uses.proceeds f) :
    Lists.read (.logic .allOf) [28,29,30,33,34,35] ⟨some true,.checks (parts x.government x.obligation f)⟩ =
      .resolved (.test (.condition true)) ↔ treatedSmall x = true ∧ section146Inapplicable x = true := by
  have a := six_requirements x.government x.obligation f
  simp only [checked,true_and] at a
  rw [← a]
  simp only [section146Inapplicable,treatedSmall,route,ok,tribal,noTED,special,source]
  cases qualifiedManufacturing x.government x.obligation f with
  | none => simp
  | some b => cases b <;> cases publicUse x <;> simp

theorem deemed_private (x : Financing) (h : route x = .specialPrivate) :
    treatedPrivate x ∧ ¬Alt.isPrivate x.obligation.uses := by
  have f : special x = some true := by unfold route at h; grind
  unfold special at f; split at f <;> try contradiction
  rename_i _ t _
  have w := (six_requirements _ _ _).1 f
  have a := (two_uses _ _ _ w.1).1 f
  simp [treatedPrivate,h]; grind
end TaxLaw.Tribal
