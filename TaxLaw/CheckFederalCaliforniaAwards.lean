import TaxLaw.CheckAlternatives
import TaxLaw.OrdinaryAndSimplifiedCredits
import TaxLaw.PartialForeignItems
import TaxLaw.MilestonesAndLabor

namespace TaxLaw.CheckFederalCaliforniaAwards
open Lean StatutoryCheck

open StateCreditLaw ExpenseLaw CompanyGroupLaw

/-- One 2025 installment of California Competes. The available pool
    includes both regimes. Other claims include the combined group. -/
structure Award where
  milestones : Milestones
  otherCreditsUsingFiveMillion : Nat
  deriving Repr, ToJson, FromJson

def remaining (x : Award) := min x.milestones.capacity (5000000-x.otherCreditsUsingFiveMillion)
def capped (x : Award) := {x.milestones with capacity := remaining x}
def gap : Outcome Monitoring := .needs "Verify approval, annual earned amount and the taxpayer's aggregate share."

def applyCredit (x : Award) :=
  inYear x.milestones.yearBeginning (liftAnswer (afterAgreement (capped x)) .ordinary gap)

def Agreement (x : Award) (v : Monitoring) : Prop :=
  let m := x.milestones
  m.committeeApprovedWrittenTerms ∧ 5*m.allocatedToTaxpayer ≤ m.jointPool ∧ m.earned ≤ m.allocatedToTaxpayer ∧
  v.priority = m.inPriorityArea ∧ v.earned = Incentives.grant m.earned (some 6) ∧
  v.current = ⟨min (remaining x) m.earned, m.earned - remaining x,0⟩ ∧
  (v.reviewRequired ↔ ¬m.small ∨ m.FTBfindsReviewNeeded) ∧
  v.tellGOBizDetails = m.possibleBreach ∧ v.addedTax19051 = m.approvedTaxRecaptureThisYear

theorem award_agrees (x : Award) (y : Outcome Monitoring) :
    applyCredit x = y ↔ thisYear x.milestones.yearBeginning (liftLaw (Agreement x) .ordinary gap) y := by
  by_cases h : x.milestones.yearBeginning = 2025
  · have field : ∀ v, afterAgreement (capped x) = some v ↔ Agreement x v := by
      intro v
      rw [approve_review_assess]
      simp [capped, Agreement, h]
    exact year_agrees _ _ _ _ (lift_agrees _ _ _ _ _ field)
  · simp [applyCredit, thisYear, inYear, h, eq_comm]

def installment : Award := ⟨⟨2025,true,true,150000000,30000000,4000000,false,false,false,0,6000000⟩,2000000⟩
def jobs := rule _ applyCredit award_agrees installment

structure Amount where
  stateASCBeforeReductions : Nat
  deriving Repr, ToJson, DecidableEq

def dollars (v : Nat) : Outcome Amount := .ordinary ⟨v⟩
def simplified (x : Simplified) :=
  inYear x.currentYear (liftAnswer (alternative41 true x) dollars .outside)

def Selected (x : Simplified) (v : Nat) :=
  x.validlyMade ∧ x.electedFrom = 2025 ∧
  (∀ n, x.firstYearRevokedWithConsent = some n → n > 2025) ∧ SimplifiedCredit true x.history v

theorem simplified_agrees (x : Simplified) (y : Outcome Amount) :
    simplified x = y ↔ thisYear x.currentYear (liftLaw (Selected x) dollars .outside) y := by
  by_cases h : x.currentYear = 2025
  · have field : ∀ v, alternative41 true x = some v ↔ Selected x v := by
      intro v
      rw [continuing_asc]
      simp [Selected, h]
      grind
    exact year_agrees _ _ _ _ (lift_agrees _ _ _ _ _ field)
  · simp [simplified, thisYear, inYear, h, eq_comm]

def research := rule _ simplified simplified_agrees (labHistory false)

def missingFactors : Outcome (Int × Nat) :=
  .needs "Check the election, U.S. factors, Subpart F and overlap with U.S. source income."
def edge (x : ForeignLine) := liftAnswer (edgeAmount x) .ordinary missingFactors
theorem edge_agrees (x : ForeignLine) (y : Outcome (Int × Nat)) :
    edge x = y ↔ liftLaw (ExtentOfLine x) .ordinary missingFactors y :=
  lift_agrees _ _ _ _ _ (domestic_and_controlled x)

def water := rule _ edge edge_agrees (twoStreams 100 30)

/-- Ownership reflects §318 attribution and removes the excluded preferred
    shares from the value test. FTB Notice 2006-4 denies §24402. -/
structure Shares where
  corporateRecipient : Bool
  votingPower : Nat
  allVotingPower : Nat
  countedValue : Nat
  allCountedValue : Nat
  deriving Repr, ToJson, FromJson
inductive Dividend where
  | belowOwnership | ownershipMetNo24402Deduction
  deriving Repr, ToJson, DecidableEq

def ownership (x : Shares) :=
  (x.allVotingPower > 0 && x.votingPower * 5 ≥ x.allVotingPower) ||
  (x.allCountedValue > 0 && x.countedValue * 5 ≥ x.allCountedValue)

def verified (x : Shares) :=
  x.votingPower ≤ x.allVotingPower && x.countedValue ≤ x.allCountedValue

def update : Outcome Dividend := .needs "Reconcile voting power and value after ownership attribution."

def distribute (x : Shares) :=
  if !x.corporateRecipient then .outside
  else if !verified x then update
  else if ownership x then .special .ownershipMetNo24402Deduction else .ordinary .belowOwnership

def TwentyPercent (x : Shares) : Prop :=
  (x.allVotingPower ≠ 0 ∧ 100*x.votingPower ≥ 20*x.allVotingPower) ∨
  (x.allCountedValue ≠ 0 ∧ 100*x.countedValue ≥ 20*x.allCountedValue)

theorem dividend_agrees (x : Shares) (y : Outcome Dividend) :
    distribute x = y ↔ (¬x.corporateRecipient ∧ y = .outside) ∨
      (x.corporateRecipient ∧ ((¬verified x ∧ y = update) ∨
        (verified x ∧ ((TwentyPercent x ∧ y = .special .ownershipMetNo24402Deduction) ∨
          (¬TwentyPercent x ∧ y = .ordinary .belowOwnership))))) := by
  have h : ownership x = true ↔ TwentyPercent x := by
    simp [ownership, TwentyPercent]
    omega
  simp [distribute, ← h]
  grind

def corporateOwner := rule _ distribute dividend_agrees ⟨true,19,100,20,100⟩

theorem state_election_starts_in_2025 :
    simplified (labHistory true) = .ordinary ⟨780⟩ ∧
    simplified (labHistory false) = .ordinary ⟨1500⟩ ∧
    simplified {labHistory true with electedFrom := 2024} = .outside := by decide +kernel

theorem competition_has_two_caps :
    (afterAgreement (capped installment)).map (·.current.carried) = some 1000000 ∧
    applyCredit {installment with milestones.allocatedToTaxpayer := 30000001} = gap :=
  by decide +kernel

theorem shares_are_alternative_tests :
    distribute ⟨true,19,100,20,100⟩ = .special .ownershipMetNo24402Deduction ∧
    distribute ⟨true,19,100,19,100⟩ = .ordinary .belowOwnership :=
  by decide +kernel

end TaxLaw.CheckFederalCaliforniaAwards
