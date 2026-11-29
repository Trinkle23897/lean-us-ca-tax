import TaxLaw.PensionReduction
namespace TaxLaw.Subclauses
open Lean
open PersonalCredit TaxCode.Individual

structure Line21 where
  form1040line18 : Nat
  foreign1 : Nat
  care2 : Nat
  form8978to6l : Nat
  deriving ToJson,FromJson,Repr
def Line21.room (x : Line21) :=
  x.form1040line18-(x.foreign1+x.care2+x.form8978to6l)
structure AnnualR where
  adult : AdultR
  onJointReturn : Option AdultR
  filing7703 : Filing
  apartAllYear : Bool
  nonresidentAfterElections : Bool
  agi : Int
  room : Line21
  deriving ToJson,FromJson,Repr
def preparedR (x : AnnualR) (form : Bool) : ScheduleR :=
  ⟨x.adult.claimant form,
   (x.onJointReturn.map (·.claimant form)).getD ⟨false,false,0⟩,
   x.filing7703,x.apartAllYear,x.nonresidentAfterElections,
   x.adult.offset form + (x.onJointReturn.map (·.offset form)).getD 0,x.agi,x.room.room⟩

structure ComputedR where
  personQualified : Bool
  spouseQualified : Bool
  disabilityIncome : Nat
  spouseDisabilityIncome : Nat
  initialLimit : Nat
  allowableInitial : Nat
  untaxedReduction : Nat
  halfOfExcessAGIInHalfDollars : Nat
  section22AmountHalfDollars : Nat
  allowed : Nat
  deriving Repr,DecidableEq,ToJson

def linesR (p : ScheduleR) : ComputedR :=
  let joint := p.status == .mfj
  let limit := if joint && qualifiesR p.first && qualifiesR p.spouse then 7500
               else if p.status == .mfs then 3750 else 5000
  let amount := min limit (limitR p.first + if joint then limitR p.spouse else 0)
  let excess := p.agi.toNat - if joint then 10000 else if p.status == .mfs then 5000 else 7500
  ⟨qualifiesR p.first, joint && qualifiesR p.spouse, p.first.taxableDisabilityIncome,
   p.spouse.taxableDisabilityIncome,limit,amount,p.benefitsNetOf104a4,
   excess,2*(amount-p.benefitsNetOf104a4)-excess,amountR p⟩
theorem schedule_rate (p : ScheduleR) :
    let y := linesR p
    y.allowed = if p.nonresidentAlien || (p.status == .mfs && !p.separateApartAllYear)
      then 0 else min p.availableTax ((15*y.section22AmountHalfDollars + 100)/200) := rfl

structure ReturnR where
  room : Nat
  literal : ComputedR
  filingInstructions : ComputedR
  credit? : Option Nat
  deriving Repr,ToJson
def consideredR (x : AnnualR) : ReturnR :=
  let a := linesR (preparedR x false)
  let b := linesR (preparedR x true)
  ⟨x.room.room,a,b,if a.allowed == b.allowed then some a.allowed else none⟩
theorem no_conflicting_dollars (x : AnnualR) (v : Nat) :
    (consideredR x).credit? = some v ↔
    amountR (preparedR x false) = v ∧ amountR (preparedR x true) = v := by
  simp only [consideredR,linesR,beq_iff_eq];split <;> grind
theorem tax_room (x : AnnualR) (v : Nat) (used : (consideredR x).credit? = some v) :
    v ≤ x.room.room := by
  rw [←((no_conflicting_dollars ..).mp used).1]
  exact cannot_exceed_room _

def pensionCredit (x : AnnualR) : Except String ReturnR := do
  if (x.filing7703 == .mfj) != x.onJointReturn.isSome then
    throw "Schedule R needs both individuals on a joint return. Use a single claimant on other returns."
  return consideredR x
end TaxLaw.Subclauses
