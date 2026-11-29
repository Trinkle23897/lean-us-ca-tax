import TaxLaw.RentalPeriod
namespace TaxLaw.FinancingLaw
open Lean
-- Entrants are for this project after the relevant determination
-- and before the next one. Each income limit uses the proper
-- family size of the relevant unit and the project's elections.
structure Entrant where
 sameBuilding : Bool
 comparableOrSmaller : Bool
 requiredLowIncomeUnit : Bool
 currentIncome : Nat
 applicableIncomeLimit : Nat
 areaMedian : Nat
 deriving Repr,ToJson,FromJson
structure Continuing where
 metLimitAtOccupancyOrEarlierDetermination : Bool
 latestIncome : Nat
 applicableIncomeLimit : Nat
 deepRentSkewProject : Bool
 credit42Allowed : Bool
 interveningNewResidents : List Entrant
 deriving Repr,ToJson,FromJson
def causesLoss (x : Continuing) (e : Entrant) :=
 (!x.credit42Allowed || e.sameBuilding) &&
 (if x.deepRentSkewProject then e.requiredLowIncomeUnit && 5*e.currentIncome>2*e.areaMedian
 else e.comparableOrSmaller && e.currentIncome>e.applicableIncomeLimit)
def keepEligible (x : Continuing) :=
 x.latestIncome≤x.applicableIncomeLimit ||
 (x.metLimitAtOccupancyOrEarlierDetermination &&
  (10*x.latestIncome≤(if x.deepRentSkewProject then 17 else 14)*x.applicableIncomeLimit ||
   !x.interveningNewResidents.any (causesLoss x)))
def EntrySafe (x : Continuing) (e : Entrant) : Prop :=
 (x.credit42Allowed → e.sameBuilding) →
 (if x.deepRentSkewProject then e.requiredLowIncomeUnit → 100*e.currentIncome≤40*e.areaMedian
  else e.comparableOrSmaller → e.currentIncome≤e.applicableIncomeLimit)
theorem unrelated_building (x : Continuing) (e : Entrant) :
 causesLoss x e=false ↔ EntrySafe x e := by
 cases d:x.deepRentSkewProject <;> cases a:x.credit42Allowed <;>simp [causesLoss,EntrySafe,d,a] <;>grind
theorem still_low_income (x : Continuing) (v : Bool) :
 some (keepEligible x)=some v ↔ (v ↔
 x.latestIncome≤x.applicableIncomeLimit ∨ (x.metLimitAtOccupancyOrEarlierDetermination ∧
 (100*x.latestIncome>(if x.deepRentSkewProject then 170 else 140)*x.applicableIncomeLimit →
    ∀ p∈x.interveningNewResidents, EntrySafe x p))) := by
 cases d:x.deepRentSkewProject <;>
   simp [keepEligible,ExclusionLaw.sameAnswer v,d,←unrelated_building] <;> grind
def nextUnit (income : Nat) (same : Bool) : Continuing :=
 ⟨true,income,60000,false,true,[⟨same,true,true,60001,60000,100000⟩]⟩

-- Separate §42(g)(2)(D) test for the owner. Uses the assumed
-- income ceiling which maintains the average when a unit has
-- not previously been taken into account. Death, vacancy,
-- initially ineligible households and general tenancy tests
-- require separate evaluation.
structure CreditTenant where
 qualifiedInitially : Bool
 stillRentRestricted : Bool
 currentIncome : Nat
 applicableLimit : Nat
 thisAreaMedian : Nat
 averagedIncomeElection : Bool
 deepRentSkew : Bool
 newOccupancies : List Entrant
 deriving Repr,ToJson,FromJson
def threshold42 (x : CreditTenant) :=
 if x.averagedIncomeElection then max (60*x.thisAreaMedian) (100*x.applicableLimit)
 else 100*x.applicableLimit
def breaks42 (x : CreditTenant) (e : Entrant) :=
 e.sameBuilding && (if x.deepRentSkew then
   e.requiredLowIncomeUnit && (100*e.currentIncome>40*e.areaMedian ||
       (x.averagedIncomeElection && e.currentIncome>e.applicableIncomeLimit))
 else e.comparableOrSmaller && e.currentIncome>e.applicableIncomeLimit)
def still42 (x : CreditTenant) :=
 x.qualifiedInitially && x.stillRentRestricted &&
 (1000*x.currentIncome≤(if x.deepRentSkew then 17 else 14)*threshold42 x ||
 !x.newOccupancies.any (breaks42 x))
theorem rent_and_available_unit (x : CreditTenant) (v : Bool) :
 some (still42 x)=some v ↔ (v ↔ x.qualifiedInitially ∧ x.stillRentRestricted ∧
 (∀ e∈x.newOccupancies, breaks42 x e →
   10000*x.currentIncome≤(if x.deepRentSkew then 170 else 140)*threshold42 x)) := by
 cases h:x.deepRentSkew <;>simp [still42,ExclusionLaw.sameAnswer v,h] <;>grind
def creditUnit (rent : Bool) : CreditTenant :=
 ⟨true,rent,84000,40000,100000,true,false,(nextUnit 84000 true).interveningNewResidents⟩
end TaxLaw.FinancingLaw
