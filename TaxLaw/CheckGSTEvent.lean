import TaxLaw.StatutoryCheck
import TaxLaw.GenerationExemptions

namespace TaxLaw.CheckGSTEvent
open Lean StatutoryCheck
open GST (Person Event Occasion)

/-- A permitted payment is negligible only when actuarial standards
    establish a probability *strictly* below five percent. -/
inductive Access where
  | barred
  | permitted
  | actuarial (numerator denominator : Nat)
  deriving Repr, ToJson, FromJson

def valid : Access → Bool
  | .actuarial p q => q > 0 && p ≤ q
  | _ => true

def possible : Access → Bool
  | .barred => false
  | .permitted => true
  | .actuarial p q => 20 * p ≥ q

inductive Party where
  | individual (generationsBelow : Int)
  | trust (skipStatusOfEachInterest : List Bool) (futureNonSkip : Access)
  | other
  deriving Repr, ToJson, FromJson

def partyValid : Party → Bool
  | .trust _ a => valid a
  | _ => true

def person : Party → Person
  | .individual n => .natural n
  | .trust holders a => .trust holders (possible a)
  | .other => .other

def Skips : Party → Prop
  | .individual n => 2 ≤ n
  | .trust holders a =>
      (holders ≠ [] ∧ ∀ s ∈ holders, s = true) ∨
      (holders = [] ∧ (a = .barred ∨ ∃ p q, a = .actuarial p q ∧ 20 * p < q))
  | .other => False

theorem skip_person (p : Party) : GST.skip (person p) = true ↔ Skips p := by
  cases p with
  | other | individual => simp [person, GST.skip, Skips]
  | trust holders a =>
    cases holders with
    | nil => cases a <;> simp [person, GST.skip, Skips, possible]; grind
    | cons h t => simp [person, GST.present_trust, Skips]

def missingProbability := "Verify the numerator and positive denominator of the actuarial probability."

def classify (p : Party) : Outcome Bool :=
  if partyValid p then .ordinary (GST.skip (person p)) else .needs missingProbability

def PersonLaw (p : Party) (y : Outcome Bool) : Prop :=
  (¬partyValid p ∧ y = .needs missingProbability) ∨
  (partyValid p ∧ ∃ b : Bool, (b ↔ Skips p) ∧ y = .ordinary b)

theorem classified (p : Party) (y) : classify p = y ↔ PersonLaw p y := by
  simp [PersonLaw, ← skip_person, classify]
  grind

def parties := rule PersonLaw classify classified (.trust [] (.actuarial 1 20))

theorem remoteness_boundary :
    classify (.trust [] (.actuarial 49 1000)) = .ordinary true ∧
    classify (.trust [] (.actuarial 50 1000)) = .ordinary false ∧
    classify (.trust [true] (.actuarial 50 1000)) = .ordinary true := by decide +kernel

structure OccasionFacts where
  subjectToEstateOrGiftTax : Bool
  fromTrust : Bool
  directRecipient : Party
  interestEnds : Bool
  nonSkipInterestRemains : Bool
  futureSkip : Access
  descendantDiesAndThisPortionPassesToSkipPersons : Bool
  actualOrDeemedDistribution : Bool
  distributee : Party
  deriving Repr, ToJson, FromJson

def occasion (f : OccasionFacts) : Occasion :=
  ⟨f.subjectToEstateOrGiftTax, f.fromTrust, person f.directRecipient,
    f.interestEnds, f.nonSkipInterestRemains, possible f.futureSkip,
    f.descendantDiesAndThisPortionPassesToSkipPersons, f.actualOrDeemedDistribution,
    person f.distributee⟩

def Occurs (f : OccasionFacts) (k : Option Event) : Prop :=
  let direct := f.subjectToEstateOrGiftTax ∧ Skips f.directRecipient
  let ends := f.fromTrust ∧ f.interestEnds ∧ ¬f.subjectToEstateOrGiftTax ∧
    (f.descendantDiesAndThisPortionPassesToSkipPersons ∨ (¬f.nonSkipInterestRemains ∧ possible f.futureSkip))
  let pays := f.fromTrust ∧ f.actualOrDeemedDistribution ∧ Skips f.distributee
  (direct ∧ k = some (if f.fromTrust then .directTrust else .directOther)) ∨
  (ends ∧ k = some .termination) ∨
  (¬direct ∧ ¬ends ∧ ((pays ∧ k = some .distribution) ∨ (¬pays ∧ k = none)))

theorem event_priority (f : OccasionFacts) (k) : GST.event (occasion f) = k ↔ Occurs f k := by
  simp [GST.event, GST.terminated, GST.distribution, occasion, Occurs, ← skip_person]
  grind

def allocation (f : GST.Election2631) : Outcome Nat :=
  if f.earlierValidAllocations > Wealth.exclusion then .needs "Check the earlier allocations."
  else if !GST.power f then .outside
  else if f.attemptsToRevoke then .special 0
  else .ordinary (min f.requested (GST.available f.earlierValidAllocations))

/-- Largest part of a proposed allocation allowed by the individual
    limit. Assume the property-specific limitations in §26.2632-1
    have already been applied. This test does not make an election. -/
def Allowance (f : GST.Election2631) (v : Outcome Nat) : Prop :=
  let power := f.individualTransferorOfProperty ∧ f.byTransferorOrExecutor
  (f.earlierValidAllocations > 13990000 ∧ v = .needs "Check the earlier allocations.") ∨
  (f.earlierValidAllocations ≤ 13990000 ∧
    ((¬power ∧ v = .outside) ∨
     (power ∧ ((f.attemptsToRevoke ∧ v = .special 0) ∨
       (¬f.attemptsToRevoke ∧ ∃ n, n ≤ f.requested ∧ n + f.earlierValidAllocations ≤ 13990000 ∧
        (n = f.requested ∨ n + f.earlierValidAllocations = 13990000) ∧ v = .ordinary n)))))

theorem allowance_exact (f : GST.Election2631) (v) : allocation f = v ↔ Allowance f v := by
  have limit (h : f.earlierValidAllocations ≤ 13990000) (n : Nat) :
      min f.requested (13990000 - f.earlierValidAllocations) = n ↔
      n ≤ f.requested ∧ n + f.earlierValidAllocations ≤ 13990000 ∧
        (n = f.requested ∨ n + f.earlierValidAllocations = 13990000) := by omega
  by_cases h : f.earlierValidAllocations ≤ 13990000
  · simp [allocation, Allowance, GST.power, Wealth.exclusion, GST.available, h, ← and_assoc, ← limit h]
    grind
  · simp [allocation, Allowance, Wealth.exclusion, h]
    grind

def elections := rule Allowance allocation allowance_exact ⟨true,true,13980000,4000000,15000,false⟩

end TaxLaw.CheckGSTEvent
