import TaxLaw.ServiceArea
import TaxLaw.CommunityExclusions
namespace TaxLaw.ProtectedLaw
open Lean
open Redress
deriving instance Repr,ToJson,FromJson for SCRA
deriving instance Repr,ToJson,DecidableEq for Protection
def civilRelief (x : SCRA) :=
 if x.qualifiedService && x.overlappingServiceDays≤x.elapsedDays then some (protectedAmounts x) else none
theorem exclude_service (x : SCRA) (v : Protection) :
 civilRelief x=some v ↔
 x.qualifiedService ∧ x.overlappingServiceDays≤x.elapsedDays ∧
 v.daysCounted+(if x.coveredActionByOrAgainstMemberOrSuccessor then x.overlappingServiceDays else 0)=x.elapsedDays ∧
 v.rateBps=(if x.qualifyingPreServiceDebtDuringService then min x.annualInterestBps 600 else x.annualInterestBps) ∧
 (v.presenceCannotEstablishResidence ↔ ¬x.caDomicile ∧ x.hereSolelyOnOrders) ∧
 v.reservationResidentAndPayFromReservation=x.nativeWithReservationResidenceOrDomicile ∧
 v.removeFromGrossRateBaseAMTAndCASources=(if x.caDomicile then 0 else x.pay) ∧
 v.AGIForLimits+v.removeFromGrossRateBaseAMTAndCASources=x.federalAGI := by
 cases v
 simp [civilRelief,protectedAmounts];grind
-- Running assessment period OR still open for a credit/refund claim
-- on December 19, 2003. Values state these distinct tests.
def open2003 (x : Bool × Bool) := x.1 || x.2
theorem previously_open (x : Bool × Bool) (v : Bool) :
 some (open2003 x)=some v ↔ (v ↔ x.1 ∨ x.2) := by
 simp [open2003,ExclusionLaw.sameAnswer v]

structure Adjustment86 where
 indexedCashPursuantToThenEffectiveRule : Bool
 increasedChapter75DeathGratuityByLaterLaw : Bool
 increase : Nat
 deriving Repr,ToJson,FromJson
def countedChange (x : Adjustment86) :=
 if x.indexedCashPursuantToThenEffectiveRule || x.increasedChapter75DeathGratuityByLaterLaw then x.increase else 0
theorem increase_since_1986 (x : Adjustment86) (v : Nat) :
 some (countedChange x)=some v ↔
 (if x.increasedChapter75DeathGratuityByLaterLaw ∨ x.indexedCashPursuantToThenEffectiveRule
 then v=x.increase else v=0) := by simp [countedChange];grind
-- Additional exclusion under §134. If tax law itself exempts
-- some amount, that rule has independent operation under (b)(2)(B).
def otherPay (x : Bool × Uniform.Allowance × Nat) :=
 if x.1 then some (Uniform.qualify x.2.2 x.2.1) else none
theorem qualified_benefit (x : Bool × Uniform.Allowance × Nat) (v : Nat) :
 otherPay x=some v ↔ x.1 ∧
 (match x.2.1 with
 | .fixed19860909 p b c => v=(if p then min (b+c) x.2.2 else 0)
 | .dependentCareAtEnactment | .travel2613 | .stateBonusOnlyForCombat => v=x.2.2
 | .unrelated | .personalVehicle => v=0) := by
 cases h : x.2.1 <;> simp [otherPay,Uniform.qualify,h] <;> grind
end TaxLaw.ProtectedLaw
