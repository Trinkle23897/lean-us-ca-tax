import California.Rates
import Lean.Data.Json

/-! Standalone 2025 taxpayer. Classification, unitary membership, situs,
    exemption status and the entity-level California tax base are supplied
    facts. All amounts here are whole dollars. -/
namespace California.Enterprise
open Lean

structure Factor where
  here : Nat
  total : Nat
  deriving FromJson, ToJson, Repr

def Factor.exceeds (x : Factor) (limit : Nat) :=
  decide (x.here > limit ∨ 4*x.here > x.total)

-- RTC 23101
def doingBusiness (active organizedOrDomiciled : Bool) (sales property payroll : Factor) :
    Option Bool :=
  if [sales,property,payroll].any (fun f => f.here > f.total) then none else
  some (active || organizedOrDomiciled || sales.exceeds 757070 ||
    property.exceeds 75707 || payroll.exceeds 75707)

/-- Ordinary tangible sales, including the throwback test. Taxability in the
    other jurisdiction is determined across the relevant combined group. -/
-- RTC 25135
def tangibleSaleHere (toUS deliveredHere shippedFromHere taxableAtDestination : Bool) :=
  (!toUS && deliveredHere) || (shippedFromHere && (toUS || !taxableAtDestination))

/-- Ordinary single-sales-factor illustration, rounding the resulting dollars.
    Excludes alternative methods and special industry formulas. -/
-- RTC 25128.7 25134
def singleSales (income : Int) (sales : Factor) : Option Int :=
  if sales.total == 0 || sales.here > sales.total then none else
  let amount := nearest (income.natAbs * sales.here : Nat) sales.total
  some (if income < 0 then -amount else amount)

inductive Minimum where
  | franchise | eligibleFirstYear | incomeOnly | exempt
  deriving FromJson, ToJson, Repr, DecidableEq

-- RTC 23153
def minimum : Minimum → Int
  | .franchise => 800
  | _ => 0

-- RTC 23151 23183 23186 23501
def cRate (financial : Bool) : Int := if financial then 1084 else 884

/-- Ordinary NOLs only. Disaster losses and other exceptional amounts are
    determined separately. The threshold uses the applicable group income. -/
-- RTC 24416.24
def allowedNOL (suspensionIncome : Int) (ordinary : Nat) :=
  if suspensionIncome < 1000000 then ordinary else 0

/-- Schedule P (100) line 5, limited downward by prior net increases. -/
-- RTC 23456
def aceAdjustment (before ace : Int) (priorNetIncrease : Nat) : Int :=
  if ace ≥ before then percent (ace-before) 75
  else -min (priorNetIncrease : Int) (percent (before-ace) 75)

structure CorpAMT where
  beforeACE : Int
  ace : Int
  priorNetIncrease : Nat := 0
  eligibleDisaster : Nat := 0
  eligibleNOL : Nat := 0
  deriving FromJson, ToJson, Repr

-- RTC 23456
def companyAMTI (a : CorpAMT) (suspensionIncome : Int) :=
  let base := a.beforeACE + aceAdjustment a.beforeACE a.ace a.priorNetIncrease
  let nol := min (allowedNOL suspensionIncome a.eligibleNOL : Int) (percent (pos base) 90)
  base - a.eligibleDisaster - nol

-- RTC 23455 23456
def companyTMT (financial : Bool) (taxable amti : Int) :=
  let exempt := pos (40000 - percent (pos (amti-150000)) 25)
  portion (pos (amti-exempt)) 665 + if financial then percent taxable 2 else 0

structure Corporation where
  financial : Bool
  status : Minimum
  incomeBeforeNOL : Int
  suspensionIncome : Int
  eligibleDisaster : Nat := 0
  eligibleNOL : Nat := 0
  scheduleP : CorpAMT
  businessAboveTMT : Nat := 0
  businessBelowTMT : Nat := 0
  priorAMT : Nat := 0
  uncappedBelowTMT : Nat := 0
  eligibleAMTCredit : Nat := 0
  deriving FromJson, ToJson, Repr

structure CorporateLine where
  taxable : Int
  minimum : Int
  regular : Int
  amti : Int
  tmt : Int
  credits : Int
  amt : Int
  tax : Int
  deriving ToJson, Repr

-- RTC 23036 23036.4 23151 23153 23455
def corporate (x : Corporation) : CorporateLine :=
  let ti := pos (x.incomeBeforeNOL - x.eligibleDisaster - allowedNOL x.suspensionIncome x.eligibleNOL)
  let floor := minimum x.status
  let regular := max floor (portion ti (cRate x.financial))
  let amti := companyAMTI x.scheduleP x.suspensionIncome
  let tmt := companyTMT x.financial ti amti
  let cap := pos (regular - max tmt floor)
  let above := min cap (min 5000000 (x.businessAboveTMT : Int))
  let prior := min (cap - above) (x.priorAMT : Int)
  let below := min (5000000 - above) (x.businessBelowTMT : Int)
  let credits := min (regular-floor) (above + prior + below + x.uncappedBelowTMT)
  let amt := pos (tmt - regular - x.eligibleAMTCredit)
  ⟨ti, floor, regular, amti, tmt, credits, amt, regular - credits + amt⟩

theorem franchise_floor (x : Corporation) : minimum x.status ≤ (corporate x).tax := by
  dsimp only [corporate, pos]; omega

structure Passive where
  hasAccumulatedEP : Bool
  gross : Nat
  passive : Nat
  relatedExpenses : Nat
  taxableLimit : Nat
  deriving FromJson, ToJson, Repr

-- RTC 23811
def excessPassive (p : Passive) : Nat × Nat :=
  if !p.hasAccumulatedEP || 4*p.passive ≤ p.gross then (0, 0) else
  let excess := (p.passive : Int) - percent p.gross 25
  let net := nearest ((p.passive-p.relatedExpenses : Nat) * excess) p.passive
  (net.toNat, min net.toNat p.taxableLimit)

structure SCorporation where
  financial : Bool
  status : Minimum
  incomeBeforeSpecialDeduction : Int
  passive : Option Passive := none
  recognizedBuiltInGain : Nat := 0
  builtInTaxBase : Nat := 0
  taxableQSubs : Nat := 0
  allowedEntityCredits : Nat := 0
  deriving FromJson, ToJson, Repr

/-- 100S line 16 removes special income taxed separately at the C rate.
    Credit input is after the entity fraction, limitations and carryovers. -/
-- RTC 23800.5 23802 23809 23811
def sCorporate (s : SCorporation) : Int :=
  let (ded, taxable) := (s.passive.map excessPassive).getD (0, 0)
  let ti := pos (s.incomeBeforeSpecialDeduction - s.recognizedBuiltInGain - ded)
  let ordinary := portion ti (if s.financial then 350 else 150)
  max (minimum s.status) (ordinary-s.allowedEntityCredits) + 800 * s.taxableQSubs +
    portion taxable (cRate s.financial) + portion s.builtInTaxBase (cRate s.financial)

/-- Form 568, Schedule IW, *total* CA income, not profit. -/
-- RTC 17942
def llcFee (income : Nat) : Nat :=
  if income < 250000 then 0 else if income < 500000 then 900 else
  if income < 1000000 then 2500 else if income < 5000000 then 6000 else 11790

theorem fee_monotone {x y : Nat} (h : x ≤ y) : llcFee x ≤ llcFee y := by
  grind [llcFee]

theorem fee_cliff : llcFee 249999 = 0 ∧ llcFee 250000 = 900 ∧
    llcFee 4999999 = 6000 ∧ llcFee 5000000 = 11790 := by decide +kernel

-- RTC 17935 17941 17948
def annualLP_LLC_LLP (liable qualifiedWaiver : Bool) : Nat :=
  if liable && !qualifiedWaiver then 800 else 0

-- RTC 17941 17942
def llc (income : Nat) (liable qualifiedWaiver : Bool) : Nat :=
  if liable && !qualifiedWaiver then 800 + llcFee income else 0

-- RTC 17942
def llcEstimatePenalty (fee timelyPaid : Nat) (prior : Option Nat) (required : Bool) :=
  if !required || prior.any (fun amount => timelyPaid ≥ amount) then 0
  else percent (fee - timelyPaid : Nat) 10

/-- The 2025 version. Payment by the applicable deadline (including any
    extension for disaster relief) is a fact. 'None' means election unavailable. -/
-- RTC 19900 19902 19904 17052.10
def pte2025 (qualified : Bool) (net prior timelyPaid : Nat) : Option Int :=
  if qualified && timelyPaid ≥ 1000 && timelyPaid * 2 ≥ prior then
    some (portion net 930)
  else none

theorem pte_missed (qualified : Bool) (net prior paid : Nat) (h : 2*paid < prior) :
    pte2025 qualified net prior paid = none := by
  simp [pte2025, show ¬ paid * 2 ≥ prior by omega]

/-- 109 unrelated business income of an exempt entity, before credits and AMT. -/
-- RTC 23731 23732
def unrelatedRegular (isTrust : Bool) (beforeSpecific : Int) :=
  let ti := pos (beforeSpecific - 1000)
  if isTrust then schedule (bands .single) ti else portion ti 884

end California.Enterprise
