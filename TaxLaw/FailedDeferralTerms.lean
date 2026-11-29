import TaxLaw.PensionRiskAndDeferredAssets
namespace TaxLaw.RetirementLaw
open Lean
/-- Apply after checking the effective date, aggregate plan and
    regulatory exclusions such as short-term deferrals. -/
inductive Arrangement where
  | deferral | sole83iStockElection | qualified219g5OtherThanAiii | eligible457b | excess415m
  | bonaFideVacationSickLeaveCompTimeDisabilityOrDeath | doesNotDefer | regulatoryExclusion
  deriving Repr, DecidableEq, ToJson, FromJson

inductive Requirement where
  | payment (termsOrAction : Payment)
  | initial (timing : Election)
  | change (timing : FurtherElection)
  deriving Repr, ToJson, FromJson

def answer : Requirement → Option Bool
  | .payment p => permittedPayment p
  | .initial x => timelyElection x
  | .change x => validChange x

structure Participant where
  arrangement : Arrangement
  planTerms : List Requirement
  actualConduct : List Requirement
  thisFailureWouldAffectParticipant : Bool
  effectiveDateAggregationCorrectionsAndAllOtherRequirementsVerified : Bool
  deriving Repr, ToJson, FromJson

def answers (p : Participant) := (p.planTerms++p.actualConduct).map answer
def appliesTo (p : Participant) := p.arrangement == .deferral && p.thisFailureWouldAffectParticipant

def affected (p : Participant) : Option Bool :=
  if !p.effectiveDateAggregationCorrectionsAndAllOtherRequirementsVerified then none
  else if !appliesTo p then some false
  else if (answers p).contains (some false) then some true
  else if (answers p).contains none then none else some false

def FailedFor (p : Participant) (v : Bool) :=
  p.effectiveDateAggregationCorrectionsAndAllOtherRequirementsVerified ∧
  if v then p.arrangement = .deferral ∧ p.thisFailureWouldAffectParticipant ∧
      ∃ t ∈ p.planTerms ++ p.actualConduct, answer t = some false
  else ¬appliesTo p ∨ ∀ t ∈ p.planTerms ++ p.actualConduct, answer t = some true

theorem one_failure_in_terms_or_operation (p : Participant) (v : Bool) :
    affected p = some v ↔ FailedFor p v := by
  have pass : (∀ t ∈ p.planTerms++p.actualConduct, answer t = some true) ↔
      (some false ∉ answers p ∧ none ∉ answers p) := by
    simp only [answers,List.mem_map]
    constructor
    · grind
    intro h t mem
    cases k : answer t with
    | none => exact (h.2 ⟨t,mem,k⟩).elim
    | some a =>
      cases a
      · exact (h.1 ⟨t,mem,k⟩).elim
      · rfl
  have fail : (∃ t ∈ p.planTerms ++ p.actualConduct, answer t = some false) ↔
        some false ∈ answers p := by simp only [answers,List.mem_map]
  simp only [FailedFor,pass,fail]
  cases v <;> simp [affected,appliesTo] <;> grind

structure Promise where
  firstDeferred : Nat
  firstNoLongerForfeitable : Option Nat
  allCompensationAndAttributableActualOrNotionalIncome : Nat
  previouslyIncluded : Nat
  deriving Repr, ToJson, FromJson

def taxableSince (x : Promise) :=
  x.firstNoLongerForfeitable.map (max x.firstDeferred)
def promiseFacts (x : Promise) :=
  x.firstDeferred > 0 && x.firstDeferred ≤ 2025 &&
  x.firstNoLongerForfeitable.all (· > 0) &&
  x.previouslyIncluded ≤ x.allCompensationAndAttributableActualOrNotionalIncome

def deferredNow (x : Promise) : Option (Nat × Option Nat) :=
  if !promiseFacts x then none else
    let since := (taxableSince x).filter (· ≤ 2025)
    some (if since.isSome then x.allCompensationAndAttributableActualOrNotionalIncome-x.previouslyIncluded else 0, since)

theorem from_later_tax_year (x : Promise) (v : Nat × Option Nat) :
    deferredNow x = some v ↔ promiseFacts x ∧
      (match x.firstNoLongerForfeitable with
       | some y => if y ≤ 2025 then v.1+x.previouslyIncluded = x.allCompensationAndAttributableActualOrNotionalIncome ∧
                       v.2 = some (max x.firstDeferred y)
                   else v = (0,none)
       | none => v = (0,none)) := by
  obtain ⟨n,time⟩ := v
  cases h : x.firstNoLongerForfeitable <;> simp [deferredNow,taxableSince,promiseFacts,h,Option.filter] <;> grind

def failing (day : Nat) : Participant :=
  ⟨.deferral,[.payment (officerAfter day)],[],true,true⟩
def exercisedPromise : Promise := ⟨2024,some 2025,30000,0⟩
end TaxLaw.RetirementLaw
