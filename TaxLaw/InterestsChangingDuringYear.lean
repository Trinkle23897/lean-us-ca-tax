import TaxLaw.TaxPeriodOfMembers
namespace TaxLaw.MembersLaw
open Lean
open California (Date)
inductive PaymentType where | interest | tax | serviceOrRent | prescribed | other
  deriving Repr,DecidableEq,ToJson,FromJson
structure DayInputs where
  firmYearIgnoringOwnerClosing : AccountingYear.Interval
  changedInterestsInYear : Bool
  attributableDay : Date
  unsignedDailyAmount : Nat
  deductible : Bool
  cashMethodForItem : Bool
  kind : PaymentType
  lowerTierPeriodIfThatEntityItem : Option AccountingYear.Interval
  attributablePortionAndTierTreatmentVerified : Bool
  contraryRegulation : Bool
  shareBPForAttributedPriorPeriod : Nat
  shareBPAtAssignedDayClose : Nat
  stillAMemberOnFirstAssignedDay : Bool
  deriving Repr,ToJson,FromJson

def basePeriod (x : DayInputs) :=
  x.lowerTierPeriodIfThatEntityItem.getD x.firmYearIgnoringOwnerClosing
def dated (x : DayInputs) :=
  x.attributableDay.valid && PteLedger.inOrder x.firmYearIgnoringOwnerClosing &&
   PteLedger.inOrder (basePeriod x) &&
   PteLedger.during x.firmYearIgnoringOwnerClosing (basePeriod x).first &&
   PteLedger.during x.firmYearIgnoringOwnerClosing (basePeriod x).last &&
   x.shareBPForAttributedPriorPeriod ≤ 10000 && x.shareBPAtAssignedDayClose ≤ 10000
def eachDay (x : DayInputs) :=
  x.lowerTierPeriodIfThatEntityItem.isSome || (x.cashMethodForItem && x.kind != .other)

structure Daily where
  assignedStamp : Nat
  rateBP : Nat
  /-- The following two amounts have denominator 10000.
      Round only when all daily shares are accumulated. -/
  partnerNumerator : Nat
  section755CapitalizedNumerator : Nat
  deriving Repr,ToJson,DecidableEq

def prior (x : DayInputs) := x.deductible && x.attributableDay.stamp < (basePeriod x).first.stamp
def apportionDay (x : DayInputs) : Daily :=
  let s := max (basePeriod x).first.stamp (min (basePeriod x).last.stamp x.attributableDay.stamp)
  let rate := if prior x then x.shareBPForAttributedPriorPeriod else x.shareBPAtAssignedDayClose
  let n := x.unsignedDailyAmount*rate
  if prior x && !x.stillAMemberOnFirstAssignedDay then ⟨s,rate,0,n⟩ else ⟨s,rate,n,0⟩

def canAllocate (x : DayInputs) :=
  dated x && x.attributablePortionAndTierTreatmentVerified && x.changedInterestsInYear && !x.contraryRegulation
inductive AllocationMethod where
  | otherPrescribedVaryingMethod
  | atDay (d : Daily)
  deriving DecidableEq,ToJson,Repr

def allocateOne (x : DayInputs) : Option AllocationMethod :=
  if canAllocate x then
    some (if eachDay x then .atDay (apportionDay x) else .otherPrescribedVaryingMethod) else none

def ExactDay (x : DayInputs) (d : Daily) :=
  d.assignedStamp = max (basePeriod x).first.stamp (min (basePeriod x).last.stamp x.attributableDay.stamp) ∧
    d.rateBP = (if prior x then x.shareBPForAttributedPriorPeriod else x.shareBPAtAssignedDayClose) ∧
    d.partnerNumerator + d.section755CapitalizedNumerator = x.unsignedDailyAmount*d.rateBP ∧
    ((prior x ∧ ¬x.stillAMemberOnFirstAssignedDay) → d.partnerNumerator=0) ∧
    ((¬prior x ∨ x.stillAMemberOnFirstAssignedDay) → d.section755CapitalizedNumerator=0)

theorem end_of_day (x : DayInputs) (d : Daily) : apportionDay x = d ↔ ExactDay x d := by
  cases d
  unfold apportionDay ExactDay
  cases prior x <;> cases x.stillAMemberOnFirstAssignedDay <;> simp <;> grind

theorem one_of_three (x : DayInputs) (v : AllocationMethod) :
    allocateOne x = some v ↔ canAllocate x ∧
    ((eachDay x ∧ ∃ d, ExactDay x d ∧ v=.atDay d) ∨ (¬eachDay x ∧ v=.otherPrescribedVaryingMethod)) := by
  simp [allocateOne,←end_of_day];grind

def oldDay (remains : Bool) : DayInputs :=
  ⟨⟨⟨2025,1,1⟩,⟨2025,12,31⟩⟩,true,⟨2024,12,10⟩,365,true,true,.tax,none,true,false,3000,0,remains⟩
end TaxLaw.MembersLaw
