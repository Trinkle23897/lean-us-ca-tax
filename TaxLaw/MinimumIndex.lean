import TaxLaw.DeductionIndex
namespace TaxLaw.PriceIndex
open Lean
open TaxCode.Individual

-- §55(d)(3),(4) round the increased amount, not the increase.
def nearest (baseYear base quantum : Nat) : Option Nat :=
  if quantum = 0 then none else
    (relative baseYear).map fun (n,d) =>
      quantum * ((2*base*(max n d) + (d*quantum)) / (2*d*quantum))

def minimum (f : Filing) : Option (Nat × Nat × Nat) := do
  let collective := f == .mfj || f == .qss
  let exempt ← nearest 2017 (if collective || f == .mfs then 109400 else 70300) 100
  let phase ← nearest 2017 1000000 100
  let splitPoint ← nearest 2011 175000 100
  return (if f == .mfs then exempt/2 else exempt,
    if collective then phase else phase/2, if f == .mfs then splitPoint/2 else splitPoint)

theorem personal6251 (f : Filing) :
    minimum f = some ((C.amtExemption f).toNat,(C.amtThreshold f).toNat,(C.amtBreak f).toNat) := by
  cases f <;> decide +kernel

def section199 (f : Filing) :=
  (federal 2017 157500 50).map fun n => if f == .mfj then 2*n else n

theorem passthrough (f : Filing) : section199 f = some (B.qbiThreshold f).toNat := by
  cases f <;> decide +kernel

-- The underlying numerical indexes are the same. Surviving spouses
-- nevertheless take different columns in §§55 and 199A.
theorem surviving_spouse :
    minimum .qss = minimum .mfj ∧
    section199 .qss ≠ section199 .mfj := by decide +kernel

structure IndexInput where
  filing : Filing
  compareBaseYear : Nat
  /-- The separate adjustment illustration has no independent legal force. -/
  nominal : Nat
  quantum : Nat
  deriving ToJson, FromJson, Repr

structure Limits where
  usOrdinaryThenCapitalEdges : List Nat
  californiaLowerEdges : List Nat
  usBasic : Nat
  caBasic : Nat
  dependentFloor : Nat
  earnedAddOn : Nat
  ageOrBlindUnit : Nat
  minimumExemptAndPhaseStartAndBreak : Nat × Nat × Nat
  qualifiedBusinessThreshold : Nat
  relativeIndex : Nat × Nat
  ifRoundIncreaseDown : Nat
  ifRoundAdjustedTotalToNearest : Nat
  deriving ToJson, Repr, DecidableEq

def observed (p : IndexInput) : Option Limits := do
  let f := p.filing
  let (n,d) ← relative 2017
  let s := Definitions.annualAmounts 2025 5540 300
  let us ← substituted 2025 f 0 0
  let floorAmount ← federal 1987 500 50
  let addon ← federal 1997 250 50
  let unit ← federal 1987 (if f == .single || f == .hoh then 750 else 600) 50
  let amt ← minimum f
  let q ← section199 f
  let costs ← relative p.compareBaseYear
  let down ← federal p.compareBaseYear p.nominal p.quantum
  let near ← nearest p.compareBaseYear p.nominal p.quantum
  return ⟨Taxable.recompute n d (some f),edges f 300,us,
    if California.narrow f then s.1 else s.2,floorAmount,addon,unit,amt,q,costs,down,near⟩

def limits (p : IndexInput) : Except String Limits :=
  match observed p with
  | some result => .ok result
  | none => .error "Choose a nonzero quantum and a base year from 1987 through 2024"

def pricing (f : Filing) : IndexInput := ⟨f,2011,175000,100⟩
end TaxLaw.PriceIndex
