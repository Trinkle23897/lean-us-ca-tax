import TaxLaw.AnnualReportingOnExchange
import TaxLaw.SourceDeductions
import TaxLaw.HousingCredit
namespace TaxLaw.ExchangeGainLaw
open Lean
open California (share portion)
open Sourced (RetirementCost)
deriving instance Repr,ToJson,FromJson for RetirementCost

/-- Net items after applicable FTB allocation and adjustment rules.
    E.g. include a negative amount for a deductible item. Each item
    belongs to just one residency period. The signed adjustments
    account for differences in loss limits and amounts for the year. -/
structure Amount where
 residentWhenTaken : Bool
 within : Int
 outside : Int
 deriving Repr,ToJson,FromJson
def both (q : Amount) := q.within+q.outside
def here (q : Amount) := if q.residentWhenTaken then both q else q.within
def there (q : Amount) := if q.residentWhenTaken then 0 else q.outside
structure Periods where
 daysResident : Nat
 items : List Amount
 stateOnlyAdjustment : Int
 worldwideAdjustments17024_5And17203 : Int
 allowedWorldDeductions17073 : Nat
 changeForLimitIgnoring17024_5h2 : Int
 determinedUnderFTBRules : Bool
 deriving Repr,ToJson,FromJson
def prorated (p : Periods) :=
 p.determinedUnderFTBRules && p.daysResident<365 &&
    (p.daysResident>0 || p.items.all (fun i=> !i.residentWhenTaken))
def hereAGI (p : Periods) := (p.items.map here).sum+p.stateOnlyAdjustment
def totalAGI (p : Periods) := (p.items.map both).sum+p.worldwideAdjustments17024_5And17203
theorem sum_of_sources (p : Periods) :
 totalAGI p-hereAGI p=(p.items.map there).sum+
          p.worldwideAdjustments17024_5And17203-p.stateOnlyAdjustment := by
 have h:∀ xs:List Amount,(xs.map both).sum=(xs.map here).sum+(xs.map there).sum:=by
    intro xs;induction xs with
    | nil=>rfl
    | cons i items ih=>cases y:i.residentWhenTaken <;>simp [both,here,there,y,ih] <;>omega
 simp only [totalAGI,hereAGI,h];omega

inductive Column where
 | california | totalAdjusted | totalTaxable | limitation
 deriving Repr,DecidableEq,ToJson,FromJson
def column (w : Column) (q : Periods) :=
 if prorated q then some (match w with
    | .california=>hereAGI q | .totalAdjusted=>totalAGI q
    | .totalTaxable=>max 0 (totalAGI q-q.allowedWorldDeductions17073)
    | .limitation=>hereAGI q+q.changeForLimitIgnoring17024_5h2) else none
theorem adjusted_amount (c : Column) (q : Periods) (v : Int) :
 column c q=some v ↔ prorated q ∧
 (c=.california → v=totalAGI q-(q.items.map there).sum-q.worldwideAdjustments17024_5And17203+q.stateOnlyAdjustment) ∧
 (c=.totalAdjusted → v=(q.items.map both).sum+q.worldwideAdjustments17024_5And17203) ∧
 (c=.totalTaxable → v=(totalAGI q-q.allowedWorldDeductions17073).toNat) ∧
 (c=.limitation → v=hereAGI q+q.changeForLimitIgnoring17024_5h2) := by
 have s:=sum_of_sources q
 cases c <;>simp [column,totalAGI] at * <;>omega

def retirementPay (q : RetirementCost × List Amount × List Amount) :=
 if Sourced.covered q.1 then some ((q.2.1.map here).sum,(q.2.2.map here).sum) else none
theorem compensation_here (q : RetirementCost × List Amount × List Amount) (v : Option (Int × Int)) :
 some (retirementPay q)=some v ↔
 (v=if Sourced.covered q.1 then some ((q.2.1.map here).sum,(q.2.2.map here).sum) else none) ∧
 (v.isSome ↔ q.1=.retirement219 ∨ q.1=.medicalOrPlan true) := by
 cases e:q.1 <;>simp [retirementPay,e,Sourced.covered] <;>grind

def moved : Periods :=
 ⟨115,[⟨true,6000,22000⟩,⟨false,9500,46000⟩],0,-2500,5706,1000,true⟩
end TaxLaw.ExchangeGainLaw
