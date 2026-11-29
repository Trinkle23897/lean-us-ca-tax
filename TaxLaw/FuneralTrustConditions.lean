import TaxLaw.EndOfEstateElection
namespace TaxLaw.FiduciaryLaw
open Lean
/-- IRC §685(b). The second ownership case means death alone
    caused the loss of purchaser ownership. Day zero is death. -/
inductive BuyerStatus where
  | ownerWithoutElection
  | deathOnly (elapsedDays : Nat)
  | otherwise
  deriving DecidableEq, Repr, FromJson, ToJson

def acceptsBuyer : BuyerStatus → Bool
  | .ownerWithoutElection => true
  | .deathOnly d => d < 60
  | .otherwise => false

structure Funeral where
  foreignTrust : Bool
  contractWithFuneralTrade : Bool
  solePurposeForTheseServices : Bool
  beneficiariesOnlyPersonsCoveredAtDeath : Bool
  contributionsOnlyByOrForThosePersons : Bool
  purchaser : BuyerStatus
  federalElectionInForce : Bool
  deriving Repr, ToJson, FromJson

def contractOnly (x : Funeral) :=
  !x.foreignTrust && x.contractWithFuneralTrade && x.solePurposeForTheseServices &&
    x.beneficiariesOnlyPersonsCoveredAtDeath && x.contributionsOnlyByOrForThosePersons &&
    acceptsBuyer x.purchaser

inductive FuneralChoice where
  | outside | buyerNoSeparateChoice | qftBoth
  deriving DecidableEq, Repr, ToJson

def funeralChoice (x : Funeral) :=
  if !contractOnly x then FuneralChoice.outside
  else if x.federalElectionInForce then .qftBoth else .buyerNoSeparateChoice

def FuneralContract (x : Funeral) :=
  ¬x.foreignTrust ∧ x.contractWithFuneralTrade ∧ x.solePurposeForTheseServices ∧
    x.beneficiariesOnlyPersonsCoveredAtDeath ∧ x.contributionsOnlyByOrForThosePersons ∧
    (x.purchaser = .ownerWithoutElection ∨ ∃ days ≤ 59, x.purchaser = .deathOnly days)

theorem election_and_sixty_days (x : Funeral) (v : FuneralChoice) :
    some (funeralChoice x)=some v ↔
      (¬FuneralContract x ∧ v = .outside) ∨
      (FuneralContract x ∧ ¬x.federalElectionInForce ∧ v = .buyerNoSeparateChoice) ∨
      (FuneralContract x ∧ x.federalElectionInForce ∧ v = .qftBoth) := by
  have q : contractOnly x ↔ FuneralContract x := by
    cases h : x.purchaser <;> simp [h,contractOnly,acceptsBuyer,FuneralContract,and_assoc]; grind
  simp [funeralChoice,←q];grind

def daySinceDeath (d : Nat) : Funeral := ⟨false,true,true,true,true,.deathOnly d,true⟩

/-- §685(d) as now numbered. The purchaser of the qualifying
    contract receives a cancellation payment; with property the
    basis is the trust's basis immediately before payment. -/
def buyerOnCancellation (x : Bool × Option Nat) : Option (Int × Option Nat) :=
  if x.1 then some (0,x.2) else none

theorem cancellation_basis (x : Bool × Option Nat) (v : Int × Option Nat) :
    buyerOnCancellation x=some v ↔ x.1 ∧ v.1=0 ∧ v.2=x.2 := by
  cases v
  simp [buyerOnCancellation]; grind
end TaxLaw.FiduciaryLaw
