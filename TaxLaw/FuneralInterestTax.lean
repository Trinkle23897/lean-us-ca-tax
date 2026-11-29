import TaxLaw.FuneralTrustConditions
namespace TaxLaw.FiduciaryLaw
open Lean
/-- All shares are determined under an accepted allocation.
    2025 resident QFT with only ordinary income; per-interest
    regular tax, before NIIT, AMT, California surtax and payments. -/
structure QFTIncome where
  qualified : Funeral
  bothBasesPerInterest : List (Nat × Nat)
  deriving Repr, ToJson, FromJson

structure EachBuyer where
  federalRegular : Nat
  stateRegular : Nat
  permitSubpartsBCDE : Bool
  exemptUS : Nat
  personalCreditHere : Nat
  deriving DecidableEq, Repr, ToJson

def usInterest (v : Nat × Nat) := TrustIncome.regular false v.1 0
def localInterest (v : Nat × Nat) :=
  (California.schedule (California.bands .single) v.2).toNat

def taxEach (x : QFTIncome) : Option EachBuyer :=
  if funeralChoice x.qualified ≠ .qftBoth ∨ x.bothBasesPerInterest = [] then none
  else some ⟨(x.bothBasesPerInterest.map usInterest).sum,
             (x.bothBasesPerInterest.map localInterest).sum,false,0,0⟩

theorem each_beneficiary_is_separate (x : QFTIncome) (v : EachBuyer) :
    taxEach x = some v ↔ FuneralContract x.qualified ∧ x.qualified.federalElectionInForce ∧
      x.bothBasesPerInterest ≠ [] ∧ ¬v.permitSubpartsBCDE ∧
      v.exemptUS=0 ∧ v.personalCreditHere=0 ∧
      v.federalRegular=(x.bothBasesPerInterest.map usInterest).sum ∧
      v.stateRegular=(x.bothBasesPerInterest.map localInterest).sum := by
  have e := election_and_sixty_days x.qualified .qftBoth
  simp at e
  cases v
  simp [taxEach,e]; grind

def twoContracts : QFTIncome :=
  ⟨{daySinceDeath 0 with purchaser:=.ownerWithoutElection},[(3000,3000),(3000,3000)]⟩

theorem same_amount_different_ownership :
   taxEach twoContracts = some ⟨600,60,false,0,0⟩ ∧
   taxEach {twoContracts with bothBasesPerInterest:=[(6000,6000)]} =
     some ⟨999,60,false,0,0⟩ := by decide +kernel
end TaxLaw.FiduciaryLaw
