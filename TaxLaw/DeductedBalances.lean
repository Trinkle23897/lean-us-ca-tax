import TaxLaw.EnergyCosts

namespace TaxLaw.Improvement
open SourceReading

inductive CreditClass where
  | ordinary | marginalOil | applicable6417

def oldest (firstAllowance origin : Nat) : CreditClass → Nat
  | .ordinary => max firstAllowance (origin-1)
  | .marginalOil => origin-5
  | .applicable6417 => origin-3

structure ClaimWindow where
  kind : CreditClass
  firstAllowance : Nat
  unusedYear : Nat
  target : Nat
  amountStillUnusedAfterEarlierPermittedYears : Nat
  remainingGeneralLimit : Nat

def inWindow (w : ClaimWindow) :=
  w.target != w.unusedYear && w.target ≥ oldest w.firstAllowance w.unusedYear w.kind &&
    w.target ≤ w.unusedYear+20
def allowedCarry (w : ClaimWindow) :=
  if inWindow w then min w.amountStillUnusedAfterEarlierPermittedYears w.remainingGeneralLimit else 0
def carryover : Article "US:39" := ⟨direct (fun x => x.firstAllowance ≤ x.unusedYear) allowedCarry⟩

structure Expired where
  provision : String
  investmentBasisReduced : Bool
  rehabilitation : Bool
  reducedResearch : Bool
  originated : Nat
  lastPossibleYear : Nat
  ceasedOrDied : Option Nat
  finallyUnavailablePortion : Nat

def within (x : Expired) :=
  if x.provision == "46" then x.investmentBasisReduced
  else if x.provision == "41" then !x.reducedResearch && x.originated ≥ 1989
  else ["51","40","43","1396","45A","45B","45D","45E","40A","45H","45L","45R"].contains x.provision

def deductibleYear (x : Expired) :=
  min (x.lastPossibleYear+1) (x.ceasedOrDied.getD (x.lastPossibleYear+1))

def afterExpiry (x : Expired) :=
  if x.provision == "46" && !x.rehabilitation then (x.finallyUnavailablePortion+1)/2
  else x.finallyUnavailablePortion

def unused : Article "US:196" :=
  ⟨direct within (fun x => (deductibleYear x,afterExpiry x))⟩

theorem no_overlap (w : ClaimWindow) (x : Expired) (same : w.unusedYear+20 = x.lastPossibleYear)
    (continuing : x.ceasedOrDied = none) (due : w.target = deductibleYear x) :
    allowedCarry w = 0 := by
  have h : ¬w.target ≤ w.unusedYear+20 := by simp [due,deductibleYear,continuing,same]
  simp [allowedCarry,inWindow,h]

inductive Injury where
  | patentUS | contractOrFiduciary | antitrustCivilInjury | other
  deriving DecidableEq

structure Case where
  cause : Injury
  awardOrCivilSettlementReported : Nat
  costToSecure : Nat
  NOLDuringInjuryAttributableToIt : Nat
  previouslyUsed172 : Nat
  previous186 : Nat

def recovery (x : Case) := min (x.awardOrCivilSettlementReported-x.costToSecure)
  (x.NOLDuringInjuryAttributableToIt-x.previouslyUsed172-x.previous186)

def compensation : Article "US:186" :=
  ⟨direct (fun x : Case => x.cause != .other) recovery⟩

structure Trust where
  contribution501c21AndUnusedPrior : Nat
  necessaryLevelFunding : Nat
  currentPaymentShortfall : Nat

def blackLung (x : Trust) :=
  let n := x.contribution501c21AndUnusedPrior
  let now := min n (max x.necessaryLevelFunding x.currentPaymentShortfall)
  (now,n-now)

def liability : Article "US:192" := ⟨direct (fun _ => true) blackLung⟩

theorem trust_carry (t : Trust) :
    (blackLung t).1+(blackLung t).2 = t.contribution501c21AndUnusedPrior := by
  simp only [blackLung]; omega

structure Service where
  domesticCorporationUSCitizenForeignSubsidiary3121l : Bool
  qualifyingExpense : Nat
  compensatedCurrent : Nat
  reimbursedPriorDeductions : Nat

def contribution : Article "US:176" := ⟨direct Service.domesticCorporationUSCitizenForeignSubsidiary3121l
  (fun x => (x.qualifyingExpense-x.compensatedCurrent,x.reimbursedPriorDeductions))⟩

end TaxLaw.Improvement
