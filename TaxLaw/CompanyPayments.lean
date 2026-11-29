import TaxLaw.CompanyEstimates

namespace TaxLaw.Advance
open SourceReading Payments Lean
open California (Date)

structure PlanSide where
  past : Past
  timelyByInstallmentDollars : Four
  paidAfterLastDollars : Nat
  deriving Repr, ToJson, FromJson

structure PlanInput where
  company : Corp.Corporation2025
  federal : PlanSide
  state : PlanSide
  regularFullYearFromFirstNoOtherTaxWaiverOrMethod : Bool
  deriving Repr, ToJson, FromJson

structure Targets where
  annualTax : Nat
  currentForException : Nat
  largeForEstimates : Bool
  noPenaltyBelow500 : Bool
  targetsCents : Four
  cumulativeShortOfTargetCents : Four
  remainingAfterAllDollars : Int
  deriving Repr, ToJson, DecidableEq

def plan (ca : Bool) (annual current minimum : Nat) (s : PlanSide) : Targets :=
  let small := !ca && current < 500
  let schedule := if small then ⟨0,0,0,0⟩ else regularPlan ca s.past current minimum
  ⟨annual,current,large ca s.past,small,schedule,shortfalls schedule s.timelyByInstallmentDollars,
   (annual:Int)-s.timelyByInstallmentDollars.sum-s.paidAfterLastDollars⟩

structure PlanResult where
  annualCombined : Int
  waivedCAMTBase : Nat
  mustFile2220ForCAMTOrLargePriorUse : Bool
  federal : Targets
  state : Targets
  deriving Repr, ToJson, DecidableEq

-- Notice 2025-27. CAMT still enters the tax and the final balance.
-- The §531/541 amount does not enter the §6655(g)(1) base.
def withAnnual (x : PlanInput) (returnTax : Corp.Both) : PlanResult :=
  let u := returnTax.federal
  let annual := u.regular - u.foreignCredit + u.beat
  let used := large false x.federal.past && priorAllowed x.federal.past &&
    x.federal.past.annualLiability < annual
  let c := returnTax.california.tax.toNat
  ⟨returnTax.netTax,u.addedCAMT,u.addedCAMT > 0 || used,
     plan false u.netTax annual 0 x.federal,
     plan true c c (California.Enterprise.minimum returnTax.classification).toNat x.state⟩

theorem tax_vs_penalty (x : PlanInput) (ret : Corp.Both) :
    (withAnnual x ret).federal.annualTax = ret.federal.netTax ∧
    (withAnnual x ret).federal.currentForException + (withAnnual x ret).waivedCAMTBase =
      ret.federal.regular-ret.federal.foreignCredit+ret.federal.beat+ret.federal.addedCAMT :=
  ⟨rfl,rfl⟩

def acceptable (ca : Bool) (p : Past) :=
  p.predecessorOrOwnTests.length ≥ 3 && p.predecessorOrOwnTests.all fun (_,limit) =>
    limit > 0 && limit ≤ 1000000 && (!ca || limit == 1000000)

def schedule (x : PlanInput) : Except String PlanResult := do
  if !x.regularFullYearFromFirstNoOtherTaxWaiverOrMethod ||
     !acceptable false x.federal.past || !acceptable true x.state.past ||
     x.company.state.bankOrFinancial || x.company.state.activities.daysInYear != 365 then
    throw "Regular C corporation, full 2025 calendar year, all applicable testing years and predecessors required"
  let taxes ← Corp.calculate x.company
  return withAnnual x taxes

-- For the cost of one fixed principal tranche only. Use adjusted
-- dates after checking holidays, actual credits, early refunds,
-- disaster extensions and installment exceptions in each jurisdiction.
structure Piece where
  state : Bool
  corporateCalendarOrdinaryConfirmed : Bool
  confirmedUnpaidCents : Nat
  start : Date
  paid : Option Date
  deriving Repr, ToJson, FromJson

structure Cost where
  lastDay : Date
  days : Nat
  sumDailyAnnualPercent : Nat
  numeratorOver36500 : Nat
  cents : Nat
  deriving Repr, DecidableEq, ToJson

def cost (s : Piece) : Except String Cost := do
  let cutoff : Date := ⟨2026,if s.state then 3 else 4,15⟩
  if !s.corporateCalendarOrdinaryConfirmed || !s.start.valid2025 || s.start.stamp < 20250415 ||
      s.paid.any (fun day => !day.valid || day.stamp < s.start.stamp) then
    throw "Check adjusted dates, applicable rates, exceptions and prior allocations for this tranche"
  let stop := s.paid.filter (fun d => d.stamp < cutoff.stamp)
  let t : Tranche := ⟨s.confirmedUnpaidCents,s.start,stop,cutoff⟩
  let last := stop.getD cutoff
  let a := Home.ordinal s.start
  let b := Home.ordinal last
  return ⟨last,b-a,weightedDays s.state a b,penaltyNumerator s.state t,penaltyCents s.state [t]⟩

def sample (big : Bool) : PlanInput :=
  let t := [(if big then 1000000 else 999999,1000000),(200000,1000000),(48000,1000000)]
  ⟨Cases.company,⟨⟨true,10000,t⟩,⟨2500,2500,2500,2500⟩,0⟩,
    ⟨⟨true,4000,t⟩,⟨1200,1600,0,1200⟩,0⟩,true⟩

def alternateMinimum : PlanInput :=
  let years := List.replicate 3 (100000000,1000000)
  ⟨Cases.largeCo,⟨⟨true,21000000,years⟩,⟨5250000,19750000,12500000,12500000⟩,0⟩,
   ⟨⟨true,8840000,years⟩,⟨2652000,9724000,0,5304000⟩,0⟩,true⟩

def outstanding (ca : Bool) : Piece := ⟨ca,true,100000,⟨2025,4,15⟩,some ⟨2025,7,15⟩⟩

def claimed (extra : Nat) : Quick := ⟨true,true,5000+extra,5000,extra,false,120,5300,true⟩

def quickRefund (q : Quick) : Except String Exam := do
  if q.adjustmentAfterExamination > q.paid then throw "Adjustment exceeds estimates"
  if !canFile q then throw "Form, timing and consolidated limitations must be established"
  return examine q

theorem early_test :
    (examine (claimed 499)).qualifiesByAmount = false ∧
    (examine (claimed 500)).refundIfAllowed = 380 ∧
    (examine (claimed 500)).excessiveIfAllowed = 300 := by decide +kernel

theorem different_priority :
    route false 300 400 400 = ⟨0,300,0⟩ ∧ route true 300 400 400 = ⟨300,0,0⟩ :=
  by decide +kernel

end TaxLaw.Advance
