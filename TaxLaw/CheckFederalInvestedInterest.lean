import TaxLaw.StatutoryCheck

namespace TaxLaw.CheckFederalInvestedInterest
open Lean StatutoryCheck

-- 2025 Form 4952. Dispositions include relevant mutual-fund
-- distributions and loss carryovers. The §469 allocations (including
-- investment rather than business status of trading expenses) apply
-- before this worksheet.
inductive Holding where
  | portfolio469e1 | otherInvestment | business (passive materialParticipation : Bool)
  | passive469 | personal
  deriving Repr, ToJson, FromJson

def included : Holding → Bool
  | .portfolio469e1 | .otherInvestment => true
  | .business p m => !p && !m
  | _ => false

structure Tally where
  grossExcludingDispositions : Nat := 0
  qualifiedDividends : Nat := 0
  ordinaryDispositionNet : Int := 0
  ntShort : Int := 0
  ntLong : Int := 0
  noninterestInvestmentDeductions : Nat := 0
  interestExpense : Nat := 0
  deductibleShortSaleCharges : Nat := 0
  deriving Repr, ToJson, FromJson

structure Source where
  holding : Holding
  taxableAfter469Exclusions : Tally
  portionOfInterestQualifiedResidence : Nat
  deriving Repr, ToJson, FromJson

def add (p : Tally) (v : Source) : Tally :=
  let q := v.taxableAfter469Exclusions
  if !included v.holding then p else
    ⟨p.grossExcludingDispositions+q.grossExcludingDispositions,p.qualifiedDividends+q.qualifiedDividends,
      p.ordinaryDispositionNet+q.ordinaryDispositionNet,p.ntShort+q.ntShort,p.ntLong+q.ntLong,
      p.noninterestInvestmentDeductions+q.noninterestInvestmentDeductions,
      p.interestExpense+(q.interestExpense-v.portionOfInterestQualifiedResidence),
      p.deductibleShortSaleCharges+q.deductibleShortSaleCharges⟩

structure Facts where
  corporation : Bool
  sources : List Source
  priorDisallowed : Nat
  ordinaryDividendElection : Nat
  ordinaryGainElection : Nat
  deriving Repr, ToJson, FromJson

def total (x : Facts) := x.sources.foldl add {}
def required (x : Facts) (t : Tally) := t.interestExpense+t.deductibleShortSaleCharges+x.priorDisallowed

def net (t : Tally) := (t.ntLong+t.ntShort+t.ordinaryDispositionNet).toNat
def preference (t : Tally) := (t.ntLong + min 0 t.ntShort).toNat

def data (x : Facts) (t : Tally) :=
  (x.sources.all fun s => !included s.holding ||
    (s.portionOfInterestQualifiedResidence ≤ s.taxableAfter469Exclusions.interestExpense &&
     s.taxableAfter469Exclusions.qualifiedDividends ≤ s.taxableAfter469Exclusions.grossExcludingDispositions)) &&
    x.ordinaryDividendElection ≤ t.qualifiedDividends &&
    x.ordinaryGainElection ≤ min (preference t) (net t)

def capacity (x : Facts) (t : Tally) :=
  t.grossExcludingDispositions-t.qualifiedDividends+
    (net t - min (net t) (preference t)) +
    (x.ordinaryDividendElection+x.ordinaryGainElection) - t.noninterestInvestmentDeductions

def netInvestment (x : Facts) (t : Tally) :=
  let capital := t.ntLong.toNat - (-t.ntShort).toNat
  let allGain := (t.ordinaryDispositionNet+t.ntShort+t.ntLong).toNat
  (allGain-capital)+x.ordinaryGainElection+
    (t.grossExcludingDispositions-t.qualifiedDividends)+x.ordinaryDividendElection -
      t.noninterestInvestmentDeductions

theorem subtract_capital_once (x : Facts) (v : Tally) : capacity x v = netInvestment x v := by
  simp only [capacity,netInvestment,net,preference]
  omega

structure Worksheet where
  allowedCents : Nat
  nextYearCents : Nat
  giveUp1hForDividendCents : Nat
  giveUp1hForGainCents : Nat
  deriving Repr, DecidableEq, ToJson

def worksheet (x : Facts) : Worksheet :=
  let t := total x
  let claimed := required x t
  let used := min (capacity x t) claimed
  ⟨used,claimed-used,x.ordinaryDividendElection,x.ordinaryGainElection⟩

def maximum (x : Facts) (y : Worksheet) : Prop :=
  let t := total x
  y.allowedCents + y.nextYearCents = required x t ∧
    y.allowedCents ≤ netInvestment x t ∧ (y.nextYearCents = 0 ∨ y.allowedCents = netInvestment x t) ∧
    y.giveUp1hForDividendCents = x.ordinaryDividendElection ∧ y.giveUp1hForGainCents = x.ordinaryGainElection

theorem line_seven_carries (x : Facts) (y : Worksheet) : worksheet x = y ↔ maximum x y := by
  cases y
  simp only [maximum,worksheet,Worksheet.mk.injEq,subtract_capital_once]
  omega

def issue := "核对 §469 分摊、住宅重叠额及 Form 4952 普通税率选择是否超过合格股息或投资净资本利得"

def run (x : Facts) : Outcome Worksheet :=
  if x.corporation then .outside
  else if data x (total x) then .ordinary (worksheet x)
  else .needs issue

def law (x : Facts) (y : Outcome Worksheet) :=
  (x.corporation ∧ y = .outside) ∨ (x.corporation = false ∧
    ((data x (total x) = false ∧ y = .needs issue) ∨
     (data x (total x) ∧ ∃ v, maximum x v ∧ y = .ordinary v)))

theorem agrees (x : Facts) (y : Outcome Worksheet) : run x = y ↔ law x y := by
  simp [run,law,← line_seven_carries]
  grind

def sample : Facts :=
  ⟨false,[⟨.portfolio469e1,⟨60000,30000,10000,-5000,50000,2500,90000,3500⟩,4000⟩,
    ⟨.business true false,{interestExpense := 50000},0⟩],1000,10000,12000⟩

theorem preference_or_carry :
    run sample = .ordinary ⟨59500,31000,10000,12000⟩ ∧
    run {sample with ordinaryGainElection := 45000} = .ordinary ⟨90500,0,10000,45000⟩ ∧
    run {sample with ordinaryGainElection := 45001} = .needs issue := by decide +kernel

end TaxLaw.CheckFederalInvestedInterest
