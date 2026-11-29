import TaxLaw.InclusionForProtectedAssets
namespace TaxLaw.RetirementLaw
open Lean
/-- Only the two specific percentage clauses in the California
    amendment. "none" means the section supplies no substitution. -/
inductive AdditionalClause where
  | failure | property | premiumInterest | other
  deriving Repr, DecidableEq, ToJson, FromJson

def namedClause (c : AdditionalClause) := c == .failure || c == .property

def substitution (x : Nat × AdditionalClause) : Option Nat :=
  if x.1 ≥ 2013 && namedClause x.2 then some 5 else none

theorem no_interest_substitution (x : Nat × AdditionalClause) (v : Option Nat) :
    some (substitution x) = some v ↔
       (v = some 5 ∧ 2013 ≤ x.1 ∧ x.2 ∈ [AdditionalClause.failure,.property]) ∨
       (v = none ∧ (x.1 < 2013 ∨ x.2 ∈ [AdditionalClause.premiumInterest,.other])) := by
  obtain ⟨n,c⟩ := x
  cases c <;> simp [substitution,namedClause] <;> grind

/-- Underpayment rates in basis points for an identified interest
    period. This computes a rate and the originating tax year,
    not the hypothetical tax deficiency or a compounded balance. -/
def rateAndYear (z : Promise × Nat) :=
  (deferredNow z.1).map (fun p => (p.2, z.2+100))

theorem premium_one_point (z : Promise × Nat) (v : Option Nat × Nat) :
    rateAndYear z = some v ↔
    (∃ n, deferredNow z.1 = some (n,v.1)) ∧ v.2 = z.2+100 := by
  cases v
  cases h : deferredNow z.1 with
  | none => simp [rateAndYear,h]
  | some pair => cases pair; simp [rateAndYear,h,eq_comm]

structure BrokenPlan where
  participant : Participant
  amountsInPlan : List Promise
  assets : List AssetIncome
  federalPremiumInterest : Nat
  statePremiumInterest : Nat
  vestedAmountsOtherRecognitionAndInterestVerifiedNoOverlap : Bool
  deriving Repr, ToJson, FromJson

def knownAmounts (x : BrokenPlan) :=
  x.vestedAmountsOtherRecognitionAndInterestVerifiedNoOverlap &&
  ((x.participant.arrangement == .deferral) || x.assets.isEmpty) &&
  x.amountsInPlan.all (fun t => (deferredNow t).isSome) &&
  x.assets.all (fun t => (propertyIncome t).isSome)

def vestedAmount (x : BrokenPlan) :=
  ((x.amountsInPlan.filterMap deferredNow).map Prod.fst).sum
def propertyAmount (x : BrokenPlan) :=
  ((x.assets.filterMap propertyIncome).map
     (fun v => v.newlyRecognizedProperty + v.employerPaymentAlsoTaxedAndNondeductible)).sum

def deferredCase (x : BrokenPlan) (fails : Bool) : Remuneration.Deferred :=
  ⟨2025,x.participant.thisFailureWouldAffectParticipant,fails,vestedAmount x,0,propertyAmount x,
   x.federalPremiumInterest,x.statePremiumInterest⟩

def planDue (x : BrokenPlan) : Option Remuneration.Deferred := do
  let b ← affected x.participant
  let r := deferredCase x b
  if knownAmounts x && (Remuneration.accelerated r != 0 || x.federalPremiumInterest+x.statePremiumInterest == 0)
  then some r else none

theorem compensation_from_failure (x : BrokenPlan) (b : Bool) (h : FailedFor x.participant b) :
    Remuneration.accelerated (deferredCase x b) =
      (if b then vestedAmount x else 0) + propertyAmount x := by
  cases b <;> simp [Remuneration.accelerated,deferredCase,FailedFor] at * <;> grind

def RecognizedPlan (x : BrokenPlan) (r : Remuneration.Deferred) :=
   knownAmounts x ∧ (Remuneration.accelerated r = 0 → x.federalPremiumInterest=0 ∧ x.statePremiumInterest=0) ∧
   ∃ b, FailedFor x.participant b ∧ r=deferredCase x b ∧
          Remuneration.accelerated r = (if b then vestedAmount x else 0) + propertyAmount x

theorem plan_and_property (x : BrokenPlan) (v : Remuneration.Deferred) :
    planDue x = some v ↔ RecognizedPlan x v := by
  simp only [planDue,Bind.bind,Option.bind_eq_some_iff,RecognizedPlan,one_failure_in_terms_or_operation]
  grind [compensation_from_failure]

def amount409 (ca : Bool) (x : BrokenPlan) :=
  (planDue x).map (fun d => (Remuneration.accelerated d,Remuneration.increase ca d))

def RateApplied (ca : Bool) (x : BrokenPlan) (v : Nat × Nat) :=
  ∃ r, RecognizedPlan x r ∧ v.1 = Remuneration.accelerated r ∧
    v.2 = (if ca then (v.1+10)/20 + x.statePremiumInterest
           else (v.1+2)/5 + x.federalPremiumInterest)

theorem premium_added_to_percentage (ca : Bool) (x : BrokenPlan) (v : Nat × Nat) :
    amount409 ca x = some v ↔ RateApplied ca x v := by
  have eq (r : Remuneration.Deferred) (h : RecognizedPlan x r) :
      Remuneration.increase ca r =
       if ca then (Remuneration.accelerated r+10)/20 + x.statePremiumInterest
       else (Remuneration.accelerated r+2)/5 + x.federalPremiumInterest := by
    obtain ⟨_,zero,b,_,rfl,_⟩ := h
    cases ca <;> simp [Remuneration.increase,deferredCase] at * <;> grind
  simp only [amount409,Option.map_eq_some_iff,plan_and_property,RateApplied]
  cases v
  grind

def deferredOfficer (day : Nat) : BrokenPlan :=
  ⟨failing day,[exercisedPromise],[],0,0,true⟩
def withAssets : BrokenPlan :=
  {(deferredOfficer 15) with assets := [employerGrossUp]}
end TaxLaw.RetirementLaw
