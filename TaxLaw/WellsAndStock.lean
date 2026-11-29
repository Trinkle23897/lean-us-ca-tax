import TaxLaw.PreferencesOnDebt
namespace TaxLaw.FinancingLaw
open Lean
open Alt
structure ServiceMonths where
 costsForProductiveWellAfter59e : Nat
 firstProductionMonth : Nat
 firstMonthOfYear : Nat
 monthsInYear : Nat
 electedPermittedDepletion? : Option Nat
 deriving Repr,FromJson,ToJson
-- Absolute month indices, half-open intervals. Round at the
-- worksheet line, with amounts in the same unit throughout.
def recoverWell (x : ServiceMonths) : Nat :=
 x.electedPermittedDepletion?.getD
  ((x.costsForProductiveWellAfter59e *
   (min (x.firstProductionMonth+120) (x.firstMonthOfYear+x.monthsInYear) -
    max x.firstMonthOfYear x.firstProductionMonth)+60)/120)
theorem intersection_or_election (x : ServiceMonths) (v : Nat) :
 some (recoverWell x)=some v ↔
 x.electedPermittedDepletion?=some v ∨
 (x.electedPermittedDepletion?=none ∧
  v=(x.costsForProductiveWellAfter59e *
   (min (x.firstMonthOfYear+x.monthsInYear) (x.firstProductionMonth+120) -
    max x.firstMonthOfYear x.firstProductionMonth)+60)/120) := by
 unfold recoverWell; cases x.electedPermittedDepletion? <;> simp [Nat.min_comm,eq_comm]
structure AllWells where
 income : Nat
 allocatedDeductions : Nat
 costsAfter59eOnProductiveWells : Nat
 costsRecovered : Nat
 deriving Repr,FromJson,ToJson
def asField (x : AllWells) : FieldCosts :=
 ⟨x.income,x.allocatedDeductions,x.costsAfter59eOnProductiveWells,x.costsRecovered⟩
def separateIDC (x : AllWells × AllWells × Bool × Int) :=
 totalDrilling (asField x.1) (asField x.2.1) x.2.2.1 x.2.2.2
def unadjustedIDC (x : AllWells) :=
 let cost := x.costsAfter59eOnProductiveWells-x.costsRecovered
 cost - (65*(x.income-(x.allocatedDeductions-cost))+50)/100
theorem independent_ceiling (x : AllWells × AllWells × Bool × Int) (v : Nat) :
 some (separateIDC x)=some v ↔
 let oil:=unadjustedIDC x.1
 let heat:=unadjustedIDC x.2.1
 v+(if x.2.2.1 then 0 else min oil ((40*x.2.2.2.toNat+50)/100))=oil+heat := by
 simp only [separateIDC,totalDrilling,Option.some.injEq,asField,drilling,unadjustedIDC]
 split <;> omega
structure OtherPreferences where
 properties613AcDeductibleBasis614 : List (Bool × Nat × Nat)
 amountUnderSpecifiedFormerParagraphs : Nat
 coveredBy56a1Or5 : Bool
 stockAcquired : California.Date
 excludedUnder1202 : Nat
 deriving Repr,FromJson,ToJson
def scatteredPreferences (x : OtherPreferences) :=
 ((x.properties613AcDeductibleBasis614.map (fun r=>taxDepletion r.1 r.2.1 r.2.2)).sum,
    if x.coveredBy56a1Or5 then 0 else x.amountUnderSpecifiedFormerParagraphs,
    if x.stockAcquired.stamp≤20100927 then (7*x.excludedUnder1202+50)/100 else 0)
theorem depletion_and_old_stock (x : OtherPreferences) (v : Nat × Nat × Nat) :
 some (scatteredPreferences x)=some v ↔
 v.1=(x.properties613AcDeductibleBasis614.map (fun r=>if r.1 then 0 else r.2.1-r.2.2)).sum ∧
 (if x.coveredBy56a1Or5 then v.2.1=0 else v.2.1=x.amountUnderSpecifiedFormerParagraphs) ∧
 (if x.stockAcquired.stamp>20100927 then v.2.2=0 else v.2.2=(7*x.excludedUnder1202+50)/100) := by
 rcases v with ⟨a,b,c⟩;simp [scatteredPreferences,taxDepletion];grind
def stockOn (day : Nat) : OtherPreferences :=
 ⟨[(true,16000,1000),(false,4000,500),(false,50,5000)],2500,true,⟨2010,9,day⟩,50000⟩
end TaxLaw.FinancingLaw
