import TaxLaw.CheckCorporateGroupCeiling
import TaxLaw.CheckCorporateSeparateDuties

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

namespace CreditCeiling

inductive Act where
  | limitation | refundElection
  deriving DecidableEq

def governingKey (a : Act) (company : Bool) : String :=
  match a, company with
  | .limitation, true => "CA:23036.4@RTC23036.4.20244211"
  | .limitation, false => "CA:17039.4@RTC17039.4.2024427"
  | .refundElection, true => "CA:23036.5@RTC23036.5.20244212"
  | .refundElection, false => "CA:17039.5@RTC17039.5.2024428"

def firstRevisedYear (a : Act) : Nat := if a == .limitation then 2027 else 2026

def under2024 {E : Type} (a : Act) (corp : Bool) (v : E) : Enactment E :=
  ⟨governingKey a corp, 2025 ≥ firstRevisedYear a,v⟩

def Predecessor {E : Type} (a : Act) (corp : Bool) (terms : Outcome E → Prop)
    (y : Outcome (Enactment E)) :=
  2025 < firstRevisedYear a ∧
    Assigned (fun v => Enactment.mk (governingKey a corp) false v) terms y

theorem applicable_edition {E : Type} {r : Outcome E} {terms : Outcome E → Prop}
    (a : Act) (corp : Bool) (h : ∀ y, r = y ↔ terms y) (y : Outcome (Enactment E)) :
    identified (under2024 a corp) r = y ↔ Predecessor a corp terms y := by
  have earlier : 2025 < firstRevisedYear a := by cases a <;> decide +kernel
  have code : (under2024 a corp : E → _) = fun v => ⟨governingKey a corp,false,v⟩ := by
    funext v
    simp [under2024,show ¬ 2025 ≥ firstRevisedYear a by omega]
  simp only [code,Predecessor,earlier,true_and]
  exact assigned h _ y

structure FilmAward where
  madeProgram4RefundElection : Bool
  electedThisAwardOn3870 : Bool
  program4CreditAllowedCents : Nat
  previouslyReceivedOrCommittedUnderEitherElectionCents : Nat
  additionalRequestedUnderBothCents : Nat
  deriving Repr, ToJson, FromJson

structure JointLimit where
  maximumAdditionalCents : Nat
  restrictedNewCents : Nat
  preexistingExcessCents : Nat
  deriving Repr, DecidableEq, ToJson

def claimAgainstAward (q : FilmAward) : Option JointLimit :=
  if !(q.madeProgram4RefundElection && q.electedThisAwardOn3870) then none else
    let top := q.program4CreditAllowedCents
    let used := q.previouslyReceivedOrCommittedUnderEitherElectionCents
    let request := q.additionalRequestedUnderBothCents
    let pay := Conform.concurrentFilmCeiling top used request
    some ⟨pay, request-pay, used-top⟩

theorem one_award_limit (q : FilmAward) (v : JointLimit) :
    claimAgainstAward q = some v ↔ q.madeProgram4RefundElection ∧ q.electedThisAwardOn3870 ∧
      v.maximumAdditionalCents + v.restrictedNewCents = q.additionalRequestedUnderBothCents ∧
      (v.maximumAdditionalCents > 0 →
       v.maximumAdditionalCents + q.previouslyReceivedOrCommittedUnderEitherElectionCents ≤ q.program4CreditAllowedCents) ∧
      (v.restrictedNewCents > 0 →
       v.maximumAdditionalCents + q.previouslyReceivedOrCommittedUnderEitherElectionCents ≥ q.program4CreditAllowedCents) ∧
      v.preexistingExcessCents + q.program4CreditAllowedCents =
        max q.previouslyReceivedOrCommittedUnderEitherElectionCents q.program4CreditAllowedCents := by
  cases v
  simp [claimAgainstAward,Conform.concurrentFilmCeiling]
  grind

def simultaneous := scopedRule one_award_limit ⟨true,true,1200,900,700⟩
def board (elections : Bool) := established "" (ConstructionLaw.act_specific elections)
    ⟨true,true,.ruleOrGuidelineOrProcedure⟩

inductive Question where
  | claims (facts : Claims)
  | doubleElection (award : FilmAward)
  | administration (action : ConstructionLaw.Rulemaking)
  deriving Repr, ToJson, FromJson

inductive Result where
  | limits (details : Report)
  | jointLimit (balance : JointLimit)
  | authorityAndException (powers : Bool × Bool)
  deriving Repr, DecidableEq, ToJson

def administer (p : Period) (co : Bool) : Question → Outcome Result
  | .claims c => identified .limits (limit p co c)
  | .doubleElection q =>
    if p == .budget2024 then identified .jointLimit (simultaneous.run q) else .outside
  | .administration a =>
    if p == .half then .outside else identified .authorityAndException ((board false).run a)

def Administered (p : Period) (co : Bool) : Question → Outcome Result → Prop
  | .claims c, y => Assigned .limits (Limited p co c) y
  | .doubleElection q, y =>
    (p = .budget2024 ∧ Assigned .jointLimit (simultaneous.law q) y) ∨ (p ≠ .budget2024 ∧ y = .outside)
  | .administration a, y =>
    (p ≠ .half ∧ Assigned .authorityAndException ((board false).law a) y) ∨ (p = .half ∧ y = .outside)

theorem administration_dated (p : Period) (co : Bool) (q : Question) (y : Outcome Result) :
    administer p co q = y ↔ Administered p co q y := by
  cases q with
  | claims c => exact assigned (annual_and_carried p co c) Result.limits y
  | doubleElection c =>
    by_cases e : p = .budget2024
    · simp [administer,Administered,e]
      exact assigned (simultaneous.agrees c) Result.jointLimit y
    · simp [administer,Administered,e]; exact eq_comm
  | administration g =>
    by_cases e : p = .half
    · simp [administer,Administered,e]; exact eq_comm
    · simp [administer,Administered,e]
      exact assigned ((board false).agrees g) Result.authorityAndException y

def recoveryLaw (co : Bool) := rule (Administered .recovery co) (administer .recovery co)
  (administration_dated .recovery co) (.claims (if co then combinedExample co 2021 else oneCredit co 2021))

def budget2025 (co : Bool) (x : Question) := identified (under2024 .limitation co) (administer .budget2024 co x)

theorem cap_under_sb175 (co : Bool) (x : Question) (y : Outcome (Enactment Result)) :
    budget2025 co x = y ↔ Predecessor .limitation co (Administered .budget2024 co x) y :=
  applicable_edition .limitation co (administration_dated .budget2024 co x) y

def currentBudget (co : Bool) := rule
  (fun x => Predecessor .limitation co (Administered .budget2024 co x)) (budget2025 co) (cap_under_sb175 co)
  (.claims (if co then combinedExample co 2025 else oneCredit co 2025))

theorem annual_overage_defers_separately :
    let r := breakdown .budget2024 true
      {(oneCredit true 2025) with orderedCredits := [regularResearch,filmIncome]}
    r.ordinaryBlockedCents = 50000000 ∧ r.deferredFilmRefundCents = 6000000 ∧
    claimAgainstAward ⟨true,true,1200,900,700⟩ = some ⟨300,400,0⟩ := by decide +kernel

end CreditCeiling
end TaxLaw.CheckCorporate
