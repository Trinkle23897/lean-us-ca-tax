import TaxLaw.MinimumUS

namespace TaxLaw.Alt
open Lean SourceReading California.Enterprise

inductive CATax where
  | franchise | bank | financial | incomeOnly | unrelated | electingS
  deriving DecidableEq, Repr, ToJson, FromJson

def subjectToP (k : CATax) := k != .electingS
def vintage (k : CATax) : Option California.Date :=
  if subjectToP k then some ⟨2015,1,1⟩ else none

def stateCorporate : Article "CA:23400" :=
  ⟨checked (fun (_ : CATax) => true) (fun k => !subjectToP k)
    (fun _ => some ⟨2015,1,1⟩) (fun _ => none) vintage (by intro k _; cases k <;> rfl)⟩

def caSmallRule : Article "CA:23455.5" :=
  ⟨direct (fun x : CATax × Bool => x.2) (fun x => subjectToP x.1)⟩

structure CATentative where
  regime : CATax
  net : Nat
  alternative : Int
  regularBeforeCredits : Nat
  excluded24667 : Nat

def twoPoints (k : CATax) := k == .financial || k == .bank

def cTax (p : CATentative) :=
  if !subjectToP p.regime then (0,0) else
  let t := (companyTMT (twoPoints p.regime) p.net p.alternative).toNat
  (t,t-(p.regularBeforeCredits-p.excluded24667))

def stateTentative : Article "CA:23455" :=
  ⟨direct (fun p => subjectToP p.regime) cTax⟩

theorem s_not_subject (s : CATentative) (e : s.regime = .electingS) :
    vintage s.regime = none ∧ cTax s = (0,0) := by simp [cTax,vintage,subjectToP,e]

theorem separate_two_percent (n a : Int) :
    companyTMT true n a - companyTMT false n a = California.percent n 2 := by
  simp [companyTMT]; omega

inductive Recovery where
  | normal | entireLifeStraightLine | year1989AMTBasisRemainingADS
  deriving DecidableEq

def aceDepreciation (serviceYear : Nat) (residentialElection24349 : Bool) :=
  if residentialElection24349 || serviceYear < 1981 || serviceYear ≥ 1990 then Recovery.normal
  else if serviceYear < 1987 then .entireLifeStraightLine else .year1989AMTBasisRemainingADS

def specialACEDeduction2025 (sectionNumber : Nat) (creditUnion : Bool) :=
  [24402,24410,24411,25106].contains sectionNumber || (creditUnion && sectionNumber == 24405)

def specialACEInterest (ch2 : Bool) (regular interest : Nat) :=
  if ch2 then interest else min regular interest

def section56CA (miningYear : Nat) (facility24372_3 : Bool) :=
  (decide (miningYear ≥ 1988),facility24372_3)

/-- Applied separately to each taxpayer. Worldwide amounts exclude
    all nonbusiness items. The verified regular Schedule R fraction
    is applied before adding items directly allocated to CA. -/
structure Allocated where
  numerator : Nat
  denominator : Nat
  beforeACEWorld : Int
  beforeACEHere : Int
  aceWorld : Int
  aceHere : Int
  priorNetCaliforniaIncrease : Nat
  deriving Repr, ToJson, FromJson

def allocable (a : Allocated) := a.denominator > 0 && a.numerator ≤ a.denominator
def portionCA (a : Allocated) (world here : Int) :=
  let amount := California.nearest (world.natAbs*a.numerator : Nat) a.denominator
  here+if world < 0 then -amount else amount

structure CAEarnings where
  before : Int
  earnings : Int
  current : Int
  accumulated : Nat
  deriving Repr, ToJson, DecidableEq

def adjusted (a : Allocated) : CAEarnings :=
  let amt := portionCA a a.beforeACEWorld a.beforeACEHere
  let ace := portionCA a a.aceWorld a.aceHere
  let net := aceAdjustment amt ace a.priorNetCaliforniaIncrease
  ⟨amt,ace,net,(a.priorNetCaliforniaIncrease+net).toNat⟩

def stateEarnings : Article "CA:23456" := ⟨direct allocable adjusted⟩

theorem ace_floor (before earnings : Int) (previous : Nat) :
    -(previous:Int) ≤ aceAdjustment before earnings previous := by
  unfold aceAdjustment; split
  · simp only [California.percent,California.nearest]; omega
  · omega

theorem bounded_downward (p : Allocated) :
    ((adjusted p).accumulated:Int) = p.priorNetCaliforniaIncrease+(adjusted p).current := by
  have h := ace_floor (adjusted p).before (adjusted p).earnings p.priorNetCaliforniaIncrease
  simp only [adjusted] at *; omega

structure OldProperty where
  section1250cOnApril1_1970 : Bool
  deductible : Nat
  straightLine : Nat

def oldExcess (p : OldProperty) :=
  if p.section1250cOnApril1_1970 then p.deductible-p.straightLine else 0

def statePreference (assets : List OldProperty) (_bond : Nat) :=
  (assets.map oldExcess).sum

def companyPreference : Article "CA:23457" :=
  ⟨direct (fun _ : List OldProperty × Nat => true) (fun x => statePreference x.1 x.2)⟩

theorem no_bond_netting :
    statePreference [⟨true,110,60⟩,⟨true,10,80⟩] 900 = 50 := by decide +kernel

end TaxLaw.Alt
