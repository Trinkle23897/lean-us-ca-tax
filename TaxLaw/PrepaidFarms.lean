import TaxLaw.BeforeThePassiveRules
import TaxLaw.SupplyAccounts
namespace TaxLaw.CarryLaw
open Lean
open Accounts
-- Prepayments limited to items otherwise deductible in later
-- years. Pub. 225 applies the test to the excessive portion.
def prepayment (x : Prepay) :=
 if validPrepay x then some (allowed x) else none
def AQualifiedFarm (x : Prepay) :=
 x.residenceOccupationOrFamily ∧
   (x.prepaidPriorThree*2<x.otherPriorThree ∨ x.extraordinaryChangeCausedExcess)
theorem previous_three (x : Prepay) (v : Quote) :
 prepayment x=some v ↔ x.cash ∧ x.tradeUseAndPrepaymentTested ∧ x.casualtyOnHand≤x.supplies ∧
 (v.qualifies ↔ AQualifiedFarm x) ∧ v.delayed+v.deductibleNow=x.supplies ∧
 (v.qualifies → v.delayed=0) ∧
 (¬v.qualifies → v.delayed=x.supplies-(x.casualtyOnHand+x.otherExpense/2)) := by
 have same:qualifiedFarmRelated x ↔ AQualifiedFarm x:=by
   simp [qualifiedFarmRelated,AQualifiedFarm,Nat.mul_comm]
 rw [←same]
 cases v;cases h:qualifiedFarmRelated x <;>simp [prepayment,validPrepay,allowed,h] <;>grind
structure FarmStatus where
 accrual : Bool
 forLaterYears : Nat
 ordinaryWithAmortizationAndDepreciation : Nat
 homeOnFarm : Bool
 mainWorkFarming : Bool
 related461k2E : Bool
 prepaidThreeYears : Nat
 otherThreeYears : Nat
 extraordinaryChangeCausedExcess : Bool
 deriving Repr,ToJson,FromJson
def mustSpread (x : FarmStatus) :=
 let tied:=x.homeOnFarm || x.mainWorkFarming || x.related461k2E
 let exempt:=tied && (2*x.prepaidThreeYears<x.otherThreeYears || x.extraordinaryChangeCausedExcess)
 !x.accrual && 2*x.forLaterYears>x.ordinaryWithAmortizationAndDepreciation && !exempt
theorem current_greater_past_less (x : FarmStatus) (v : Bool) :
 some (mustSpread x)=some v ↔
 (v ↔ ¬x.accrual ∧ x.ordinaryWithAmortizationAndDepreciation<2*x.forLaterYears ∧
  ((x.homeOnFarm ∨ x.mainWorkFarming ∨ x.related461k2E) →
    (2*x.prepaidThreeYears≥x.otherThreeYears ∧ ¬x.extraordinaryChangeCausedExcess))) := by
 cases v <;>simp [mustSpread] <;>grind
inductive FarmExpense where
 | supplies (usedOrConsumed ordinaryYear : Nat) (onHandBecauseCasualtyDiseaseOrDrought : Bool)
 | poultryOnlyForSale (soldOrOtherwiseDisposed : Nat)
 | poultryForUseOrBoth (monthsOfLife : Nat)
 deriving Repr,ToJson,FromJson,DecidableEq
inductive FarmTiming where
 | ordinary | year (n : Nat) | capitalizeAndAmortizeMonths (n : Nat)
 deriving DecidableEq,Repr,ToJson
def timePortion (x : FarmStatus × FarmExpense) : Option FarmTiming :=
 if !mustSpread x.1 then some .ordinary else
 match x.2 with
 | .supplies u n protectedByException=>some (if protectedByException then .ordinary else .year (max u n))
 | .poultryOnlyForSale n=>some (.year n)
 | .poultryForUseOrBoth m=>if m>0 then some (.capitalizeAndAmortizeMonths (min 12 m)) else none
theorem three_expenses (x : FarmStatus × FarmExpense) (v : FarmTiming) :
 timePortion x=some v ↔
 (¬mustSpread x.1 ∧ v=.ordinary) ∨
 (mustSpread x.1 ∧ match x.2 with
 | .supplies u n b=>(b ∧ v=.ordinary) ∨ (¬b ∧ v=.year (max u n))
 | .poultryOnlyForSale n=>v=.year n
 | .poultryForUseOrBoth m=>m>0 ∧ v=.capitalizeAndAmortizeMonths (min m 12)) :=by
 cases e:mustSpread x.1 <;>cases h:x.2 <;>simp [timePortion,e,h] <;>grind
def smallFarm : FarmStatus := ⟨false,55000,100000,true,false,false,150000,300000,false⟩
-- RTC §§24681, 24682. An unknown controlling exception cannot
-- be treated as explicit statewide adoption. Specific calculations
-- below require the chosen question to be in the adopted text.
def adoptsTitle (exception : Option Bool) := exception.map (!·)
theorem except_as_provided (exception : Option Bool) (v : Bool) :
 adoptsTitle exception=some v ↔
 (v=true ∧ exception=some false) ∨ (v=false ∧ exception=some true) := by
 cases exception <;>simp [adoptsTitle];grind
end TaxLaw.CarryLaw
