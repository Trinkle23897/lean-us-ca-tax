import TaxLaw.PensionAveraging
namespace TaxLaw.RetirementLaw
open Lean
open California (Date)
open Savings (rounded)
/-- Separate numbers for the two bases when they differ. Box 2a
    excludes the appreciation in box 6. Boxes 2a, 3 and 6 have
    already been reconciled to all payments for this participant. -/
structure Boxes where
  taxableWithoutNUA : Nat
  pre1974Part : Nat
  deferredNUA : Nat
  actuarial : Nat
  deriving Repr, DecidableEq, ToJson, FromJson

inductive PensionMethod where
  | regular | capitalOnly | averageOnly | both
  deriving Repr, DecidableEq, ToJson, FromJson

def capitalPart (e : PensionMethod) := e == .capitalOnly || e == .both
def averaging (e : PensionMethod) := e == .averageOnly || e == .both

def sameAveraging (q : PensionMethod × PensionMethod) := averaging q.1 == averaging q.2

theorem one_averaging_method (q : PensionMethod × PensionMethod) (v : Bool) :
    some (sameAveraging q) = some v ↔
      (v ↔ (q.1 ∈ [PensionMethod.averageOnly,.both] ↔ q.2 ∈ [PensionMethod.averageOnly,.both])) := by
  simp [sameAveraging,averaging]
  grind

structure OneRecipient where
  boxes : Boxes
  election : PensionMethod
  includeNUA : Bool
  dateOfDeath : Option Date
  remainingEligibleDeathBenefit : Nat
  estateTaxAttributedToDistribution : Nat
  deriving Repr, ToJson, FromJson

def taxableNow (p : OneRecipient) :=
  p.boxes.taxableWithoutNUA + if p.includeNUA then p.boxes.deferredNUA else 0

def capitalNow (p : OneRecipient) :=
  if capitalPart p.election
  then let gain := p.boxes.pre1974Part
       gain + if p.includeNUA then rounded (gain*p.boxes.deferredNUA) p.boxes.taxableWithoutNUA else 0
  else 0

def exclusionNow (p : OneRecipient) :=
  if p.dateOfDeath.any (fun d => d.stamp < 19960821)
  then min (taxableNow p) (min 5000 p.remainingEligibleDeathBenefit) else 0

def estateNow (ca : Bool) (p : OneRecipient) :=
  if ca then 0 else p.estateTaxAttributedToDistribution

/-- Keep the gain ratio at full precision and round the two
    allocations to whole dollars. Any remainder stays ordinary. -/
def allocateHere (p : OneRecipient) (amount : Nat) :=
  if taxableNow p = 0 then 0 else rounded (amount * capitalNow p) (taxableNow p)

structure TaxParts where
  postponedNUA : Nat
  deathExclusion : Nat
  capitalEstate : Nat
  ordinaryEstate : Nat
  capitalBase : Nat
  ordinaryBeforeEstate : Nat
  deriving Repr, DecidableEq, ToJson, FromJson

def canAllocate (ca : Bool) (p : OneRecipient) :=
  p.boxes.pre1974Part ≤ p.boxes.taxableWithoutNUA &&
   (!capitalPart p.election || p.boxes.pre1974Part > 0) &&
   p.dateOfDeath.all (fun d => d.valid && d.year ≤ 2025) &&
   (estateNow ca p == 0 || p.dateOfDeath.isSome) &&
   capitalNow p ≤ taxableNow p &&
   allocateHere p (exclusionNow p) ≤ exclusionNow p &&
   allocateHere p (estateNow ca p) ≤ estateNow ca p

def splitIncome (ca : Bool) (p : OneRecipient) : Option TaxParts :=
  let death := exclusionNow p
  let e := estateNow ca p
  let cd := allocateHere p death
  let ce := allocateHere p e
  let gain := capitalNow p
  let ordinary := taxableNow p-gain
  if !canAllocate ca p || cd+ce > gain || (death-cd)+(e-ce) > ordinary then none
  else some ⟨if p.includeNUA then 0 else p.boxes.deferredNUA,death,ce,e-ce,
            gain-cd-ce,ordinary-(death-cd)⟩

def AccountedFor (ca : Bool) (p : OneRecipient) (a : TaxParts) :=
  canAllocate ca p ∧
  a.postponedNUA + taxableNow p = p.boxes.deferredNUA + p.boxes.taxableWithoutNUA ∧
  a.deathExclusion = exclusionNow p ∧
  a.capitalEstate = allocateHere p (estateNow ca p) ∧
  a.capitalEstate+a.ordinaryEstate = estateNow ca p ∧
  a.capitalEstate+a.capitalBase+allocateHere p a.deathExclusion = capitalNow p ∧
  a.ordinaryEstate ≤ a.ordinaryBeforeEstate ∧
  a.capitalBase+a.capitalEstate+a.ordinaryBeforeEstate+a.deathExclusion = taxableNow p

theorem income_counted_once (ca : Bool) (p : OneRecipient) (a : TaxParts) :
    splitIncome ca p = some a ↔ AccountedFor ca p a := by
  have rest : (if p.includeNUA then 0 else p.boxes.deferredNUA)+taxableNow p =
      p.boxes.deferredNUA+p.boxes.taxableWithoutNUA := by
    unfold taxableNow
    split <;> omega
  cases a
  simp only [AccountedFor,splitIncome]
  grind [canAllocate]

theorem no_california_estate_reduction (p : OneRecipient) (a : TaxParts)
    (ok : splitIncome true p = some a) :
    a.ordinaryEstate = 0 ∧ a.capitalEstate = 0 := by
  have h := (income_counted_once _ _ _).mp ok
  simp [AccountedFor,estateNow] at h
  omega

theorem repeal_date (p : OneRecipient)
    (h : ∀ d, p.dateOfDeath = some d → 19960821 ≤ d.stamp) :
    exclusionNow p = 0 := by
  cases e:p.dateOfDeath <;> simp [exclusionNow,e]
  grind

def lumpGift : OneRecipient := ⟨⟨50000,10000,25000,0⟩,.both,true,some ⟨2025,1,2⟩,0,4500⟩
end TaxLaw.RetirementLaw
