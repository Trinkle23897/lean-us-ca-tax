import TaxLaw.DwellingDays

namespace TaxLaw.Dwelling
open SourceReading Lean

inductive Permission where
  | exempt | valid | pending | revoked | denied | missing
  deriving DecidableEq

def licensed : Permission → Bool
  | .exempt | .valid | .pending => true
  | _ => false

def careRecipient (child incapable : Bool) (age : Nat) := child || 65 ≤ age || incapable

def office (regular exclusive principal adminHere substantialAdminElsewhere
    customers detached employee employerConvenience simultaneouslyRentedToEmployer : Bool) :=
  regular && exclusive && (principal || (adminHere && !substantialAdminElsewhere) || customers || detached) &&
    (!employee || employerConvenience) && !simultaneouslyRentedToEmployer

def storage (regular holdsRetailWholesaleStockOrSamples soleFixed : Bool) :=
  regular && holdsRetailWholesaleStockOrSamples && soleFixed

def dayCare (regular eligibleCareTrade : Bool) (status : Permission) :=
  regular && eligibleCareTrade && licensed status

def daycareShare (exclusive : Bool) (hours available cost : Nat) :=
  if exclusive then cost else min cost ((cost*hours+available/2)/available)

theorem home_tests :
    office true false true false false false false false false false = false ∧
    storage true true true = true ∧ dayCare true true .pending = true ∧
    dayCare true true .denied = false ∧ daycareShare false 2190 8760 4000 = 1000 := by decide

/-- One elected office, area allocated among eligible uses without
    duplication. Income ceiling after non-home expenses. Daycare
    prorates the prescribed rate. No current carry under this method.
    Any pre-existing carry from actual expenses is left untouched. -/
def simple (monthsDaysAndArea : List (Nat × Nat)) (percentNumerator percentDenominator room : Nat)
    : Option Nat :=
  if monthsDaysAndArea.length != 12 || percentDenominator == 0 ||
     percentDenominator < percentNumerator then none else
    let sum := (monthsDaysAndArea.map (fun m => if 15 ≤ m.1 then min 300 m.2 else 0)).sum
    let den := 12*percentDenominator
    some (min (min 1500 room) ((5*sum*percentNumerator+den/2)/den))

theorem july_start :
    simple (List.replicate 6 (0,0) ++ [(12,420)] ++ List.replicate 5 (30,420)) 1 1 900 = some 625 := by
  decide +kernel

structure Cap where
  other : Nat
  operating : Nat
  depreciating : Nat
  laterOperations : Nat
  laterDepreciation : Nat
  deriving DecidableEq, Repr, ToJson

def order (gross other operations last : Nat) : Cap :=
  let room := gross-other
  let paid := min operations room
  let endUse := min last (room-paid)
  ⟨other,paid,endUse,operations-paid,last-endUse⟩

theorem home_ceiling (income first op dep : Nat) :
    let r := order income first op dep
    r.operating+r.depreciating = min (income-first) (op+dep) ∧
      r.operating+r.laterOperations = op ∧ r.depreciating+r.laterDepreciation = dep ∧
      (r.laterOperations > 0 → r.depreciating = 0) := by simp only [order]; omega

structure Lease where
  individualOrS : Bool
  qualifyingUnitExcludingHotel : Bool
  calendarBlocks : List Day
  rentToEmployerWorkingThere : Bool
  grossRent : Nat
  /-- Eligible regardless of use, ALLOCABLE to this rental. -/
  independentlyDeductiblePart : Nat
  nonoccupancyDirect : Nat
  wholeOperating : Nat
  wholeDepreciating : Nat
  pastOperation : Nat
  pastDepreciation : Nat
  deriving Repr, ToJson, FromJson

structure Report where
  days : Calendar
  usedAsResidence : Bool
  shortExclusion : Bool
  income : Nat
  independentlyDeductibleElsewhere : Nat
  allowed : Cap
  rentalNet : Int
  removedFromPassiveCalculation : Bool
  deriving DecidableEq, Repr, ToJson

def covers (l : Lease) := l.individualOrS && l.qualifyingUnitExcludingHotel &&
  (l.calendarBlocks.map Day.count).sum ≤ 365 && (calendar l.calendarBlocks).actual > 0

def disallowed (l : Lease) :=
  let a := calendar l.calendarBlocks
  excluded a || (residence a && l.rentToEmployerWorkingThere)

def exceptionReport (l : Lease) : Report :=
  let a := calendar l.calendarBlocks
  let income := if excluded a then 0 else l.grossRent
  ⟨a,residence a,excluded a,income,l.independentlyDeductiblePart,
     ⟨0,0,0,l.pastOperation,l.pastDepreciation⟩,income,excluded a⟩

def normalReport (l : Lease) : Report :=
  let a := calendar l.calendarBlocks
  let first := l.independentlyDeductiblePart + l.nonoccupancyDirect
  let o := splitExpense a l.wholeOperating
  let d := splitExpense a l.wholeDepreciating
  let use := if limited a then order l.grossRent first (o+l.pastOperation) (d+l.pastDepreciation)
    else
      -- Carry retains its own §280A(c)(5) ceiling in a later
      -- nonresidential year. Current expenses go first here.
      let later := order l.grossRent (first+o+d) l.pastOperation l.pastDepreciation
      {later with other := first, operating := o+later.operating, depreciating := d+later.depreciating}
  let amount := (l.grossRent:Int)-use.other-use.operating-use.depreciating
  ⟨a,residence a,false,l.grossRent,0,use,amount,limited a⟩

def lease (l : Lease) := if disallowed l then exceptionReport l else normalReport l

def rentalSection : Article "US:280A" :=
  ⟨checked covers disallowed normalReport exceptionReport lease (fun _ _ => rfl)⟩

theorem no_rental_result (x : Lease) (small : excluded (calendar x.calendarBlocks) = true) :
    let r := lease x
    r.income = 0 ∧ r.rentalNet = 0 ∧
      r.allowed = ⟨0,0,0,x.pastOperation,x.pastDepreciation⟩ ∧
      r.independentlyDeductibleElsewhere = x.independentlyDeductiblePart := by
  simp [lease,disallowed,exceptionReport,small]

structure Purpose where
  individualOrS : Bool
  home280A : Bool
  qualifies162Or212OneOrTwo : Bool
  mainlyHorses : Bool
  electionPostponed : Bool
  firstYear : Nat
  testedYear : Nat
  lastYearClosed : Nat
  profitableYearsCounting280A : List Nat
  secretaryRebuts : Bool
  gross : Nat
  regardless : Nat
  onlyIfBusiness : Nat

def window (p : Purpose) := if p.mainlyHorses then 7 else 5
def firstPeriod (p : Purpose) :=
  p.electionPostponed && p.firstYear ≤ p.testedYear && p.testedYear < p.firstYear+window p
def testEnd (p : Purpose) :=
  if firstPeriod p then p.firstYear+window p-1 else p.testedYear

def presumption (p : Purpose) : Option Bool :=
  let last := testEnd p
  if last > p.lastYearClosed then none else
    let years := (p.profitableYearsCounting280A.filter
      (fun n => n ≥ p.firstYear && n ≤ last && last < n+window p)).eraseDups
    some (!p.secretaryRebuts && years.length ≥ (if p.mainlyHorses then 2 else 3))

def noHobbyLimit (p : Purpose) :=
  p.home280A || p.qualifies162Or212OneOrTwo || presumption p == some true

/-- The second component is BEFORE applying §67 and state adjustments. -/
def hobbyLimit (p : Purpose) := (p.regardless,min p.onlyIfBusiness (p.gross-p.regardless))

def hobby : Article "US:183" :=
  ⟨checked (fun p => p.individualOrS && p.firstYear ≤ p.testedYear && (presumption p).isSome)
    noHobbyLimit (fun p => some (hobbyLimit p)) (fun _ => none)
    (fun p => if noHobbyLimit p then none else some (hobbyLimit p)) (fun _ _ => rfl)⟩

theorem interim_years (p : Purpose) (e : firstPeriod p = true)
    (early : p.lastYearClosed+1 < p.firstYear+window p) : presumption p = none := by
  simp [presumption,testEnd,e]; omega

end TaxLaw.Dwelling
