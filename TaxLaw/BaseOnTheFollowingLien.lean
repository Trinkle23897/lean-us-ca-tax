import TaxLaw.SupplementScope
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.RealEstateLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)

structure Reappraised where
  actual : Date
  onSupplementalRoll : Bool
  latestRevaluation : Bool
  newValueDollars : Nat
  deriving Repr, ToJson, FromJson

def newAndEarly (x : Reappraised) :=
  x.onSupplementalRoll && x.latestRevaluation && x.actual.month ≤ 6

-- BOE 2023/056 and 2024/053. Both inflation factors are 1.02.
-- Does §75.18 require the adjustment at the following January lien date?
def nextRoll (k : String) (x : Reappraised) : Option (Resolution (Option (Date × Nat))) := do
  guard (k=="75.18" && x.actual.valid && (x.actual.year==2023 || x.actual.year==2024))
  return .onlyWhen (newAndEarly x) none (some (⟨x.actual.year+1,1,1⟩,102*x.newValueDollars))

def juneOrJuly (june : Bool) : Reappraised :=
  ⟨if june then ⟨2024,6,30⟩ else ⟨2024,7,1⟩,true,true,400000⟩

theorem start_of_year_adjustment :
    resolve (nextRoll "75.18") (juneOrJuly true)=some (some (⟨2025,1,1⟩,40800000)) ∧
    resolve (nextRoll "75.18") (juneOrJuly false)=some none := by decide +kernel

def followingYearCents (d : Date) (amount : Nat) :=
  if newAndEarly ⟨d,true,true,amount⟩ then 102*amount else 100*amount

theorem matches_supplemental_factor (d : Date) (n : Nat)
    (td : d.valid) (dt : d.year = 2023 ∨ d.year = 2024) :
    resolve (nextRoll "75.18") ⟨d,true,true,n⟩ =
      some (if d.month ≤ 6 then some (⟨d.year+1,1,1⟩,followingYearCents d n) else none) := by
  rcases dt with y|y <;> by_cases h : d.month≤6 <;>
    simp [nextRoll,guard,td,y,resolve,Resolution.onlyWhen,Resolution.result,followingYearCents,newAndEarly,h]

theorem next_supplemental_year (k : String) (x : Reappraised) (v : (Option (California.Date × Nat))) :
    resolve (nextRoll k) x=some v ↔ permits (nextRoll k) x v :=
  prescribed_effect (nextRoll k) x v
end TaxLaw.RealEstateLaw
