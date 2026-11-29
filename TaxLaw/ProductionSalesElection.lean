import TaxLaw.CreditAssignments
namespace TaxLaw.StateCreditLaw
open Lean
open California (Date)
open Incentives (SalesPeriod filmSales2025)

def priorQuarter (d : Date) : Nat :=
   if d.month≤3 then (d.year-1)*10000+1001
   else d.year*10000+100*(1+3*(d.quarter-2))+1

structure ProductionRefundWindow where
  started : Date
  election : Date
  couldFirstClaim : Date
  lastReturnDue : Date
  certificateAndStatements : Bool
  concurrentRefundClaim : Bool
  deriving Repr,ToJson,FromJson

def refundDates (x : ProductionRefundWindow) :=
  x.started.valid && x.election.valid && x.couldFirstClaim.valid && x.lastReturnDue.valid &&
  x.started.year≥2009 && x.started.stamp≤x.election.stamp &&
  priorQuarter x.started≤x.lastReturnDue.stamp && x.lastReturnDue.stamp≤x.election.stamp

def cashWindow (x : ProductionRefundWindow) : Option (Nat × Nat × Bool) :=
   if refundDates x && x.certificateAndStatements && x.election.stamp≤x.couldFirstClaim.stamp then
      some (priorQuarter x.started,x.lastReturnDue.stamp,x.concurrentRefundClaim)
   else none

theorem elect_with_certificate (x : ProductionRefundWindow) (v : Nat × Nat × Bool) :
    cashWindow x=some v ↔ refundDates x ∧ x.certificateAndStatements ∧
      x.election.stamp≤x.couldFirstClaim.stamp ∧
      v=(priorQuarter x.started,x.lastReturnDue.stamp,x.concurrentRefundClaim) := by
   simp [cashWindow];grind

theorem published_calendar :
    priorQuarter ⟨2015,7,10⟩=20150401 ∧ priorQuarter ⟨2025,3,31⟩=20241001 := by decide +kernel

/-- State Part 1 amounts only. Exclude §§6051.2,6051.5,6201.2,6201.5,
    Parts 1.5 and 1.6 and Art. XIII §35. Ordinary five-year periods
    and separate refund deadlines are verified before applying the cap. -/
structure FilmSales where
  period : SalesPeriod
  calendarYear : Nat
  grandfathered : Bool
  forecastAndBudgetRelief : Bool
  deriving Repr,ToJson,FromJson

def restrictedYear (x : FilmSales) :=
   !x.grandfathered && (x.calendarYear==2024 ||
     ((x.calendarYear==2025 || x.calendarYear==2026) && !x.forecastAndBudgetRelief))

def refundRoom (x : FilmSales) :=
   if restrictedYear x then min (5000000-x.period.groupAlreadyClaimedThisCalendarYear) x.period.unclaimed
   else x.period.unclaimed

def refundOffsets (x : FilmSales) : Option (Nat × Nat × Nat) :=
   let p := x.period
   if !p.timelyIrrevocableEligibleCredit || x.calendarYear<2024 ||
     (restrictedYear x && p.groupAlreadyClaimedThisCalendarYear>5000000) then none
   else if restrictedYear x then some (filmSales2025 p)
   else
     let cash := min p.refundableTaxRemittedInStatutoryWindow p.unclaimed
     let offset := min p.offsettableTaxWithinFiveYears (p.unclaimed-cash)
     some (cash,offset,p.unclaimed-cash-offset)

theorem only_group_room (x : FilmSales) (v : Nat × Nat × Nat) :
   refundOffsets x=some v ↔ x.period.timelyIrrevocableEligibleCredit ∧ x.calendarYear≥2024 ∧
    (restrictedYear x → x.period.groupAlreadyClaimedThisCalendarYear≤5000000) ∧
    v.1=min (refundRoom x) x.period.refundableTaxRemittedInStatutoryWindow ∧
    v.2.1=min (refundRoom x-v.1) x.period.offsettableTaxWithinFiveYears ∧
    v.1+v.2.1+v.2.2=x.period.unclaimed := by
   obtain ⟨a,b,c⟩:=v
   cases h : restrictedYear x <;> simp [refundOffsets,refundRoom,h,filmSales2025,Nat.min_comm] <;> grind

/-- Quarterly calendar filer, excess surviving the statutory cap years. -/
def limitExcess (x : Bool × Nat × Nat × Nat) :=
   let first := if x.1 then 2027 else 2022
   if first≤x.2.1 && x.2.1<first+5 then min x.2.2.1 x.2.2.2 else 0

theorem excess_five_years (x : Bool × Nat × Nat × Nat) (v : Nat) :
  some (limitExcess x)=some v ↔ Rules.Clauses
    ((x.1 ∧ 2027≤x.2.1 ∧ x.2.1≤2031) ∨ (¬x.1 ∧ 2022≤x.2.1 ∧ x.2.1≤2026))
    False 0 (min x.2.2.1 x.2.2.2) 0 v := by
    cases h : x.1 <;> simp [h,limitExcess,Rules.Clauses] <;> grind

def groupSales (released : Bool) : FilmSales :=
   ⟨⟨true,650000,4700000,100000,380000⟩,2025,false,released⟩
end TaxLaw.StateCreditLaw
