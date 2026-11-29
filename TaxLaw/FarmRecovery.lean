import TaxLaw.RecoveredBasis
namespace TaxLaw.Markets
open Lean SourceReading
open California (Date)

-- Number the years starting the day after acquisition. Leap-day
-- conventions must be resolved separately. E.g. 8y1d is in year 9.
def yearOfSale (acquired sold : Date) :=
  let anniversaries := sold.year-acquired.year
  let passed := sold.stamp > (ISO.afterMonths acquired (12*anniversaries)).stamp
  max 1 (anniversaries + if passed then 1 else 0)
def conservationRate (year : Nat) := 100-20*(year-5)
def costShareRate (year : Nat) := 100-10*(year-10)
structure Farm where
  taxpayer175 : Nat
  received : Date
  excluded126 : Nat
  deriving Repr, ToJson, FromJson
def conserved (d s : Date) (f : Farm) (gain : Nat) :=
  min gain (percentDollars f.taxpayer175 (conservationRate (yearOfSale d s)))
def sharedCost (f : Farm) (sale : Date) (gain otherOrdinary : Nat) :=
  min (gain-otherOrdinary) (percentDollars f.excluded126 (costShareRate (yearOfSale f.received sale)))
-- At precisely ten years, the statute uses <10 and >10. Reject
-- that date rather than settling a gap in §1255(a)(3) in the model.
def costDates (q : Farm) (sold : Date) :=
  q.excluded126 == 0 ||
    (possible q.received sold && (ISO.afterMonths q.received 120).stamp != sold.stamp)
def farmLand : Article "US:1252" :=
  ⟨direct (fun x : Date × Date × Farm × Nat =>
     possible x.1 x.2.1 && x.2.2.1.taxpayer175 > 0 && yearOfSale x.1 x.2.1 ≤ 9)
     (fun x => conserved x.1 x.2.1 x.2.2.1 x.2.2.2)⟩
def excludedPayments : Article "US:1255" :=
  ⟨direct (fun x : Farm × Date × Nat × Nat => x.1.excluded126 > 0 && costDates x.1 x.2.1)
     (fun x => sharedCost x.1 x.2.1 x.2.2.1 x.2.2.2)⟩
theorem prior_ordinary_first (f : Farm) (s : Date) (gain used : Nat) (ok : used ≤ gain) :
    used+sharedCost f s gain used ≤ gain := by
  unfold sharedCost; omega

-- Amounts before full recognition on sale. Undivided interests
-- alone get proportional allocation. Remove amounts proved unrelated.
structure DepletionCost where
  qualifying263616617 : Nat
  previouslyRecaptured617 : Nat
  depletionReducingBasis : Nat
  provedUnrelated : Nat
  fractionalInterest : Option Fraction
  deriving Repr, ToJson, FromJson
def mineralCost (x : DepletionCost) :=
  let entire := x.qualifying263616617-x.previouslyRecaptured617+
      x.depletionReducingBasis-x.provedUnrelated
  match x.fractionalInterest with
  | none => entire
  | some f => (2*entire*f.owned+f.total)/(2*f.total)
def validMinerals (x : DepletionCost) :=
  x.previouslyRecaptured617 ≤ x.qualifying263616617 &&
  x.provedUnrelated ≤ x.qualifying263616617-x.previouslyRecaptured617+x.depletionReducingBasis &&
  x.fractionalInterest.all (fun v => v.valid && v.owned > 0)
def mineralSale : Article "US:1254" :=
  ⟨direct (fun x : Bool × DepletionCost × Nat => x.1 && validMinerals x.2.1)
     (fun x => min (mineralCost x.2.1) x.2.2)⟩

structure Terrain where
  convertedWetland : Bool := false
  convertedByOwner : Bool := false
  highlyErodibleCropland : Bool := false
  farmedIncludingGrazing : Bool := false
  farmedBeyondGrazing : Bool := false
  carriedBasisFromTaintedLand : Bool := false
  deriving Repr, ToJson, FromJson
def restricted (p : Terrain) :=
  p.carriedBasisFromTaintedLand ||
  (p.convertedWetland && (p.convertedByOwner || p.farmedIncludingGrazing || p.farmedBeyondGrazing)) ||
  (p.highlyErodibleCropland && p.farmedBeyondGrazing)
def specialLand (realizedGain alreadyOrdinary lossRecognized : Nat) : Entry :=
  {ordinary := ↑(realizedGain-alreadyOrdinary), capital := ⟨0,-(lossRecognized:Int)⟩}
def wetland : Article "US:1257" :=
  ⟨direct (fun x : Terrain × Nat × Nat × Nat =>
     restricted x.1 && x.2.2.1 ≤ x.2.1 && (x.2.1 == 0 || x.2.2.2 == 0))
     (fun x => specialLand x.2.1 x.2.2.1 x.2.2.2)⟩
theorem avoid_double_count (g used l : Nat) (ok : used ≤ g) :
    (used:Int)+(specialLand g used l).net = (g:Int)-l := by
  simp only [specialLand, Entry.net]; omega
theorem erosion_and_grazing :
    restricted {highlyErodibleCropland := true,farmedIncludingGrazing := true} = false ∧
    restricted {convertedWetland := true,farmedIncludingGrazing := true} = true :=
  by decide +kernel
end TaxLaw.Markets
