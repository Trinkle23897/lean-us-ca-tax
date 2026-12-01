import TaxLaw.ReviewEvidence
import TaxLaw.ReviewCorporateImportedRates

namespace TaxLaw.ReviewCorporate
open CodeConstructionLaw ReviewEvidence
open Lean (FromJson ToJson)

structure WineTestPeriod where
  returnNumber : Nat
  declared : Nat
  measured : Nat
  deriving Repr, ToJson, FromJson

/-- Milligallons of untaxpaid wine, one premises and one tax class.
    Tax tolerance over six returns differs from single-bottle labeling limits. -/
structure WineTests where
  firstReturn : Nat
  periods : List WineTestPeriod
  goodCommercialPractice : Bool
  classAndTestRecordsVerified : Bool
  deriving Repr, ToJson, FromJson

def wineVolume (p : WineTests) : Option (Bool × Nat) := do
  let marked : Nat := (p.periods.map (·.declared)).sum
  let actual : Nat := (p.periods.map (·.measured)).sum
  guard (p.classAndTestRecordsVerified && marked > 0 &&
    p.periods.map (·.returnNumber) == (List.range 6).map (fun i => p.firstReturn+i))
  let variance := ((actual : Int) - marked).natAbs
  let tolerated := p.goodCommercialPractice && 200*variance ≤ marked
  return (tolerated,if tolerated then marked else actual)

def wineExcess (p : WineTests) : List (Norm Effect) :=
  let tested := wineVolume p
  let within := tested.any (·.1)
  [clause True False (.right "With revenue secure Treasury may prescribe tolerance up to half of one percent."),
   clause tested.isNone False (.missing "Six consecutive return periods and same-class fill-test records under 27 CFR 24.255."),
   clause within False (.barred "Assessment and collection on excess within the prescribed tax tolerance."),
   clause tested.isSome within (.duty "Tax the entire actual amount when removed from bond."),
   clause tested.isSome False (.units "removal base in milligallons" (tested.getD (false,0)).2)]

def volumeAtLimit (excess : Nat) : WineTests :=
  ⟨1,[⟨1,200000,200000+excess⟩,⟨2,200000,200000⟩,⟨3,200000,200000⟩,
      ⟨4,200000,200000⟩,⟨5,100000,100000⟩,⟨6,100000,100000⟩],true,true⟩

def wineQuantityTolerance : Rule := rule wineExcess (volumeAtLimit 5000)

theorem averaged_over_six_returns :
    wineVolume (volumeAtLimit 5000) = some (true,1000000) ∧
    wineVolume (volumeAtLimit 5001) = some (false,1005001) ∧
    wineVolume {volumeAtLimit 1 with goodCommercialPractice := false} = some (false,1000001) ∧
    wineVolume {volumeAtLimit 1 with firstReturn := 2} = none := by decide +kernel

inductive KegSize where
  | barrelFraction (denominator : Nat) | fiveGallons | thirtyLiters | fiftyLiters | outside
  deriving Repr, ToJson, FromJson

/-- Exact physical capacities in barrels before 27 CFR 25.156 rounding.
    One U.S. liquid gallon equals 3.785411784 liters. -/
def kegCapacity : KegSize → Option (Nat × Nat)
  | .barrelFraction n => if [1,2,3,4,6,8].contains n then some (1,n) else none
  | .fiveGallons => some (5,31)
  | .thirtyLiters => some (30000000000,31*3785411784)
  | .fiftyLiters => some (50000000000,31*3785411784)
  | .outside => none

structure KegRecord where
  size : KegSize
  /-- Both readings expressed in the same inspection units. -/
  actual : Nat
  marked : Nat
  deriving Repr, ToJson, FromJson

def kegVolume (q : KegRecord) : Option (Bool × Nat) := do
  let (n,d) ← kegCapacity q.size
  guard (q.marked > 0 && q.actual > 0)
  let excess := decide (q.actual*100 > q.marked*102)
  let taxable := if excess then nearestUnit (n*q.actual*100000) (d*q.marked)
    else nearestUnit (n*100000) d
  return (excess,taxable)

def dayBarrels (day : List KegRecord) : Option (Nat × Nat) := do
  let quantities ← day.mapM kegVolume
  let outside := quantities.filter (·.1)
  return (outside.length,nearestUnit (quantities.map (·.2)).sum 1000)

def kegExcess (day : List KegRecord) : List (Norm Effect) :=
  let assessed := dayBarrels day
  let (over,taxable) := assessed.getD (0,0)
  [clause True False (.right "Treasury may prescribe barrel tolerances where revenue is secure."),
   clause assessed.isNone False (.missing "Authorized barrel or keg size and quantity measurements for each removal."),
   clause (assessed.isSome && over < day.length) False (.barred "Assessment of excess within the two-percent keg tolerance."),
   clause (assessed.isSome && over > 0) False (.duty "Use full actual quantity for over-limit kegs."),
   clause assessed.isSome False (.units "kegs over prescribed tolerance" over),
   clause assessed.isSome False (.units "taxable hundredths of a barrel for this day" taxable)]

def kegAtLimit : KegRecord := ⟨.barrelFraction 1,10200,10000⟩
def barrelTolerance : Rule := rule kegExcess [kegAtLimit,kegAtLimit]

theorem single_keg_and_daily_rounding :
    kegVolume kegAtLimit = some (false,100000) ∧
    kegVolume {kegAtLimit with actual := 10201} = some (true,102010) ∧
    dayBarrels [kegAtLimit,{kegAtLimit with actual := 10201}] = some (1,202) ∧
    kegVolume {kegAtLimit with size := .barrelFraction 7} = none ∧
    kegVolume {kegAtLimit with size := .fiveGallons} = some (false,16129) ∧
    kegVolume {kegAtLimit with size := .thirtyLiters} = some (false,25565) ∧
    kegVolume {kegAtLimit with size := .fiftyLiters} = some (false,42608) :=
  by decide +kernel
end TaxLaw.ReviewCorporate
