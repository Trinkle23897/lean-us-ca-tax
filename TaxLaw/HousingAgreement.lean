import TaxLaw.BasisWithLand
namespace TaxLaw.FinancingLaw
open Lean
open Incentives
inductive Holder where
 | individual | ordinaryCompany | partnership | sCompany
 deriving DecidableEq,Repr,ToJson,FromJson
inductive Users where
 | sole | partners | shareholders
 deriving DecidableEq,Repr,ToJson
def intended (personal : Bool) : Holder → Option Users
 | .individual => if personal then some .sole else none
 | .ordinaryCompany => if personal then none else some .sole
 | .partnership => some .partners
 | .sCompany => some .shareholders
theorem owners_not_sponsors (personal : Bool) (x : Holder) (v : Users) :
 intended personal x=some v ↔
 (v=.sole ∧ ((personal ∧ x=.individual) ∨ (¬personal ∧ x=.ordinaryCompany))) ∨
 (v=.partners ∧ x=.partnership) ∨ (v=.shareholders ∧ x=.sCompany) := by
 cases x <;> cases personal <;>simp [intended,eq_comm]

-- In §12206(b)(1)(A), the carveout precedes even the
-- location clause. Reserve an out-of-state farmworker project
-- for review; do not infer ultimate eligibility from this.
def locationTest (arg : Bool × Bool) (x : LocalProject) : Option Bool :=
 if arg.2 && !x.inCalifornia && x.exclusivelyEligibleFarmworkerSetAside then none else localAccess arg.1 x
theorem farm_exception_scope (arg : Bool × Bool) (x : LocalProject) (v : Bool) :
 locationTest arg x=some v ↔
 (arg.2 → x.exclusivelyEligibleFarmworkerSetAside → x.inCalifornia) ∧ localAccess arg.1 x=some v := by
 simp [locationTest];grind
structure Sharing where
 yearStateApplication : Nat
 yearFederalApplication : Nat
 preliminaryYear : Nat
 stateSetAside : Bool
 federalPreliminary : Bool
 partnershipOwnsProject : Bool
 lossAttributableToInsufficientEconomicEffect : Nat
 saleBeforeEndOfFederalCredit : Bool
 lastFederalCreditYear : Nat
 deriving Repr,ToJson,FromJson
def usePact (x : Sharing) :=
 x.partnershipOwnsProject && x.preliminaryYear≥2009 && (!x.stateSetAside || x.federalPreliminary)
def sharedLocal (insurer : Bool) (x : Sharing) :=
 (decide (x.yearStateApplication>x.yearFederalApplication),usePact x,
  if !insurer && usePact x && x.saleBeforeEndOfFederalCredit then
  some (x.lossAttributableToInsufficientEconomicEffect,x.lastFederalCreditYear+1) else none)
theorem separate_partnership_effect (insurer : Bool) (x : Sharing) (v : Bool × Bool × Option (Nat × Nat)) :
 some (sharedLocal insurer x)=some v ↔
 (v.1 ↔ x.yearFederalApplication<x.yearStateApplication) ∧
 (v.2.1 ↔ x.partnershipOwnsProject ∧ x.preliminaryYear≥2009 ∧ (x.stateSetAside → x.federalPreliminary)) ∧
 (if insurer || !v.2.1 || !x.saleBeforeEndOfFederalCredit then v.2.2=none
  else v.2.2=some (x.lossAttributableToInsufficientEconomicEffect,x.lastFederalCreditYear+1)) := by
 rcases v with ⟨a,b,c⟩;simp [sharedLocal,usePact,ExclusionLaw.sameAnswer a,ExclusionLaw.sameAnswer b];grind

-- Share and amounts supplied for this year, before tax limits.
structure PendingAward where
 taxYear : Nat
 alreadyPlacedAndFederalPeriodBegun : Bool
 completeSponsorCPAFiledAndProvided : Bool
 provisionalPercentageTimesReservedBasis : Nat
 taxpayerCertification : Nat
 purchasedOrAssignedShareBP : Nat
 finalProjectAmount? : Option Nat
 returnClaimedRelyingOnCPA : Bool
 copyDemandedButNotSupplied : Bool
 deriving Repr,ToJson,FromJson
def preliminaryAvailable (x : PendingAward) :=
 x.taxYear≥2023 && x.alreadyPlacedAndFederalPeriodBegun && x.completeSponsorCPAFiledAndProvided
def potential (x : PendingAward) :=
 if preliminaryAvailable x then min x.provisionalPercentageTimesReservedBasis x.taxpayerCertification else 0
def reservation (insurer : Bool) (x : PendingAward) : Option (Nat × Bool × Bool) :=
 if x.purchasedOrAssignedShareBP>10000 then none else
 let amount:=if x.copyDemandedButNotSupplied || !x.alreadyPlacedAndFederalPeriodBegun then 0
             else x.purchasedOrAssignedShareBP*(x.finalProjectAmount?.getD (potential x))
 some (amount,x.returnClaimedRelyingOnCPA && x.finalProjectAmount?.any (· != x.taxpayerCertification),insurer)
theorem withheld_until_documented (insurer : Bool) (x : PendingAward) (v : Nat × Bool × Bool) :
 reservation insurer x=some v ↔ x.purchasedOrAssignedShareBP≤10000 ∧
 (if x.alreadyPlacedAndFederalPeriodBegun ∧ ¬x.copyDemandedButNotSupplied then
   v.1=x.purchasedOrAssignedShareBP*(x.finalProjectAmount?.getD (potential x)) else v.1=0) ∧
 (v.2.1 ↔ x.returnClaimedRelyingOnCPA ∧ ∃ n,x.finalProjectAmount?=some n ∧ n≠x.taxpayerCertification) ∧
 v.2.2=insurer := by
 rcases v with ⟨a,b,c⟩;cases k:x.finalProjectAmount? <;>
  simp [reservation,k,ExclusionLaw.sameAnswer b] <;>grind
def amountPending (final? : Option Nat) : PendingAward := ⟨2025,true,true,42000,40000,5000,final?,true,false⟩
end TaxLaw.FinancingLaw
