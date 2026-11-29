import TaxLaw.SourceReading

namespace TaxLaw.PersonalCredit
open SourceReading Lean

-- One case per child/pooled attempt. Domestic §23 expense timing
-- follows payment, except in and after the final adoption year.
-- Foreign cases cannot start the clock until finalization.
def claimYear (domestic : Bool) (finalYear : Option Nat) (incurred : Nat) : Option Nat :=
  if domestic then some (if finalYear.any (· ≤ incurred) then incurred else incurred+1)
  else finalYear.map (max incurred)

theorem timing (n : Nat) :
    claimYear false none n = none ∧ claimYear true none n = some (n+1) ∧
    claimYear false (some 2025) n = some (max n 2025) := by simp [claimYear]

inductive Agency where | noFinding | state | indianTribe
  deriving DecidableEq, Repr, FromJson, ToJson
inductive AdoptionCost where
  | requiredLicensedOrDSS | directTravel | directUninsuredMedical | other
  deriving DecidableEq, Repr, FromJson, ToJson

structure Cost where
  year : Nat
  amount : Nat
  reimbursedOrFunded : Nat
  eligibleAgeOrDisabledAtExpense : Bool
  reasonableNecessaryLawfulAdoptionNotSurrogate : Bool
  otherFederalCreditOrDeduction : Bool
  kind : AdoptionCost
  deriving Repr, FromJson, ToJson

structure Adoption where
  -- Synthetic, non-identifying token. Consolidate related attempts.
  key : Nat
  domestic : Bool
  finalYear : Option Nat
  spousesChild : Bool
  jointOrEligibleSeparateAndIdentification : Bool
  qualifyingSpecialNeedsChild : Bool
  government : Agency
  foundNoReturnAndNoPlacementWithoutAssistance : Bool
  usedExpensesPreviousYears : Nat
  minorCitizenOrLegalResident : Bool
  californiaPublicCustodyAndDecree8612 : Bool
  costs : List Cost
  deriving Repr, FromJson, ToJson

def specialNeeds (x : Adoption) :=
  x.domestic && x.qualifyingSpecialNeedsChild && x.government != .noFinding &&
    x.foundNoReturnAndNoPlacementWithoutAssistance && x.finalYear == some 2025

def atOwnCost (c : Cost) := c.amount-c.reimbursedOrFunded
def eligibleSpend (x : Adoption) (c : Cost) :=
  if c.eligibleAgeOrDisabledAtExpense && c.reasonableNecessaryLawfulAdoptionNotSurrogate &&
    !c.otherFederalCreditOrDeduction && claimYear x.domestic x.finalYear c.year == some 2025
    then atOwnCost c else 0

def qualifiedExpense (x : Adoption) :=
  if x.spousesChild || !x.jointOrEligibleSeparateAndIdentification then 0
  else
    let cap := 17280-x.usedExpensesPreviousYears
    if specialNeeds x then cap else min cap (x.costs.map (eligibleSpend x)).sum

-- Exact phase-out fraction, half-up dollars on Form 8839 line 10.
def adoptionAllowed (n magi : Nat) :=
  n - (n * min 40000 (magi-259190) + 20000) / 40000

structure FederalChild where
  considered : Nat
  allowed : Nat
  refundable : Nat
  nonrefundable : Nat
  deriving DecidableEq, Repr, ToJson

def adoption23 (magi : Nat) (x : Adoption) : FederalChild :=
  let e := qualifiedExpense x
  let a := adoptionAllowed e magi
  ⟨e,a,min a 5000,a-5000⟩

theorem two_parts (magi : Nat) (x : Adoption) :
    let v := adoption23 magi x
    v.refundable ≤ 5000 ∧ v.refundable + v.nonrefundable = v.allowed ∧ v.allowed ≤ 17280 := by
  have bound : qualifiedExpense x ≤ 17280 := by
    unfold qualifiedExpense; split <;> simp_all; split <;> omega
  simp only [adoption23,adoptionAllowed]; omega

theorem end_phaseout (n magi : Nat) (over : magi ≥ 299190) :
    adoptionAllowed n magi = 0 := by
  have h : min 40000 (magi-259190) = 40000 := by omega
  rw [adoptionAllowed,h]; omega

def adoptionUS : Article "US:23" := ⟨direct (fun _ : Nat × Adoption => true)
  (fun p => adoption23 p.1 p.2)⟩

-- Employer plan, eligibility, qualified benefits for the year and
-- §137(b)(3) MAGI are separate from the §23 computation.
structure Benefits where
  child : Adoption
  exclusiveWrittenPlanMeets127OrArmedProgram : Bool
  magi137 : Nat
  qualifiedForYear : Nat
  previouslyCounted137 : Nat
  reportedOnW2T : Nat

def exclusion137 (x : Benefits) :=
  let e := x.child
  let cap := 17280-x.previouslyCounted137
  let pool := if specialNeeds e then cap else min cap x.qualifiedForYear
  if !x.exclusiveWrittenPlanMeets127OrArmedProgram || !e.jointOrEligibleSeparateAndIdentification ||
    e.spousesChild || (!e.domestic && !e.finalYear.any (· ≤ 2025)) then 0
  else adoptionAllowed pool x.magi137

def adoptionBenefits : Article "US:137" := ⟨direct (fun _ : Benefits => true)
  (fun x => (exclusion137 x,(x.reportedOnW2T:Int)-exclusion137 x))⟩

def stateCost (x : Adoption) :=
  if x.domestic && x.minorCitizenOrLegalResident && x.californiaPublicCustodyAndDecree8612 && x.finalYear == some 2025
    then ((x.costs.filter (fun c => c.year ≤ 2025 && c.kind != .other)).map atOwnCost).sum else 0
def adoptionCA (x : Adoption) := (California.adoption [stateCost x]).toNat

theorem public_custody (x : Adoption) (noAgency : x.californiaPublicCustodyAndDecree8612 = false) :
    adoptionCA x = 0 := by simp [adoptionCA,stateCost,noAgency,California.adoption]; decide +kernel

def stateAdoption : Article "CA:17052.25" := ⟨direct (fun _ : Adoption => true)
  (fun x => (adoptionCA x,"Claim in decree year, reduce deduction by allowed credit and carry until exhausted"))⟩

-- Oldest credits are used first. Only the remainder of the 2020
-- vintage expires in 2025. No part of a carry-in is refundable.
def unspent (left : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => (x-left) :: unspent (left-x) xs

theorem fifo (xs : List Nat) (limit : Nat) :
    (unspent limit xs).sum = xs.sum-limit ∧ (unspent limit xs).length = xs.length := by
  induction xs generalizing limit with
  | nil => simp [unspent]
  | cons x xs ih => simp only [unspent,List.sum_cons,List.length_cons]; have := ih (limit-x); omega

end TaxLaw.PersonalCredit
