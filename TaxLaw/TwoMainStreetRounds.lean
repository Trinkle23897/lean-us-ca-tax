import TaxLaw.OneHireOnBothReturns
import TaxLaw.AllocatedCredits
namespace TaxLaw.StateCreditLaw
open Lean
open Incentives (MainStreet Venue)
open California (Date)

inductive ComparativeReceipts where
 | calendar (old current : Nat)
 | fiscal (before first second : Nat)
 | newBusiness (began : Date) (janFebThrough28 q2 : Nat)
 deriving Repr,ToJson,FromJson

/-- Comparable integers with a common denominator. The two alternative
    fiscal tests compare either year 1 alone or the two-year mean. -/
def comparable : ComparativeReceipts → Nat × Nat
 | .calendar b c => (b,c)
 | .fiscal b c d => (2*b,min (2*c) (c+d))
 | .newBusiness day p q =>
    if day.valid && 20190101<day.stamp && day.stamp≤20200101 then (3*p,2*q) else (0,0)

def twentyBelow : ComparativeReceipts → Prop
 | .calendar b c => 0<b ∧ 5*c≤4*b
 | .fiscal b c d => 0<b ∧ (5*c≤4*b ∨ 5*(c+d)≤8*b)
 | .newBusiness day p q =>
    day.valid ∧ 20190101<day.stamp ∧ day.stamp≤20200101 ∧ p>0 ∧ 10*q≤12*p

theorem compare_books (x : ComparativeReceipts) :
    (0<(comparable x).1 ∧ 5*(comparable x).2≤4*(comparable x).1) ↔ twentyBelow x := by
  cases x <;> simp [comparable,twentyBelow] <;> grind

structure SmallApplicant where
  ledger : MainStreet
  receipts : ComparativeReceipts
  deriving Repr,ToJson,FromJson

def reviseReceipts (x : SmallApplicant) : MainStreet :=
  {x.ledger with baseGross:=(comparable x.receipts).1,comparisonGross:=(comparable x.receipts).2}

def smallIncrease (x : SmallApplicant) :=
  let b := reviseReceipts x
  if b.verifiedGroupDateElectionsEarliestUseAndAverages then some (Incentives.award2021 b) else none

def qualifyingIncrease (x : SmallApplicant) : Prop :=
  x.ledger.receivedCorrect2021Reservation ∧ x.ledger.dec2020HeadCount≤500 ∧
  ¬x.ledger.combinedReportRequiredOrAuthorized ∧ twentyBelow x.receipts ∧
  x.ledger.venue≠.sales false

theorem reserved_after_offset (x : SmallApplicant) (v : Nat) :
   smallIncrease x=some v ↔ x.ledger.verifiedGroupDateElectionsEarliestUseAndAverages ∧
   let b := x.ledger
   ((qualifyingIncrease x ∧
     v=min b.remainingPoolWhenProcessed (min 150000 (min b.jul20Jun21 b.aprJun21-b.aprJun20)-
        b.formerAllocationOrReservation)) ∨ (¬qualifyingIncrease x ∧ v=0)) := by
  simp [smallIncrease,Incentives.award2021,Incentives.reservation2021,Incentives.qualifiedSmall,
       reviseReceipts,qualifyingIncrease,←compare_books];grind

inductive MonthWork where
  | hourly (hours : Nat)
  | salary (days baseBP : Nat)
  | noWithholdingOrCompetingCredit
  deriving Repr,ToJson,FromJson

def monthlyUnits : MonthWork → Option (Nat × Nat)
  | .hourly h => some (min h 167,167)
  | .salary days bp =>
    if days≤31 && bp≤10000 then some (min (100*days) (7*433)*bp,7*433*10000) else none
  | .noWithholdingOrCompetingCredit => some (0,1)

theorem capped_month (x : MonthWork) (v : Nat × Nat) :
   monthlyUnits x=some v ↔
    match x with
    | .hourly h => v=(min 167 h,167)
    | .salary d b => d≤31 ∧ b≤10000 ∧ v=(b*min (d*100) 3031,30310000)
    | .noWithholdingOrCompetingCredit => v=(0,1) := by
   cases x <;> simp [monthlyUnits,Nat.min_comm,Nat.mul_comm] <;> grind

structure ReservationQueue where
  received : Date
  stillOpenAtReceipt : Bool
  completeQualifiedRequest : Bool
  oldUnallocated : Nat
  earlierReservations : Nat
  fteGrowthThousandths : Nat
  previousReduction : Nat
  deriving Repr,ToJson,FromJson

def initialWindow (later : Bool) (x : ReservationQueue) :=
   if later then 20211101≤x.received.stamp && x.received.stamp≤20211130
   else 20201201≤x.received.stamp && x.received.stamp≤20210115

def shopPool (later : Bool) (x : ReservationQueue) :=
   if later then 70000000+x.oldUnallocated else 100000000

def requestFace (later : Bool) (x : ReservationQueue) :=
   if later then min 150000 x.fteGrowthThousandths-x.previousReduction
   else min 100000 x.fteGrowthThousandths

def queue (later : Bool) (x : ReservationQueue) : Option (Nat × Nat) :=
   if x.received.valid && x.stillOpenAtReceipt && x.completeQualifiedRequest &&
      initialWindow later x && x.earlierReservations≤shopPool later x then
   some (min (requestFace later x) (shopPool later x-x.earlierReservations),
      (California.Statute.plusDays 30 x.received).stamp)
   else none

theorem remaining_slot (later : Bool) (x : ReservationQueue) (v : Nat × Nat) :
    queue later x=some v ↔ x.received.valid ∧ x.stillOpenAtReceipt ∧ x.completeQualifiedRequest ∧
     initialWindow later x ∧
     v.1≤requestFace later x ∧ v.1+x.earlierReservations≤shopPool later x ∧
     (v.1=requestFace later x ∨ v.1+x.earlierReservations=shopPool later x) ∧
     v.2=(California.Statute.plusDays 30 x.received).stamp := by
   cases v; simp [queue];grind

def shopDecline (last : Nat) : SmallApplicant := ⟨Incentives.smallCarry true,.fiscal 100 90 last⟩
def queued (later : Bool) : ReservationQueue :=
  ⟨if later then ⟨2021,11,30⟩ else ⟨2021,1,15⟩,true,true,0,69950000,90000,5000⟩
end TaxLaw.StateCreditLaw
