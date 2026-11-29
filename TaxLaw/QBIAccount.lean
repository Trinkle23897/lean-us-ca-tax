import TaxLaw.NetBusiness

namespace TaxLaw.QBI
open Lean TaxCode.Individual

structure PublicPartnership where
  publiclyTradedNotCorporate : Bool
  specifiedServices : Bool
  items : List Amount
  disposition751aNet : Int
  deriving Repr, ToJson, FromJson

def ptp (p : PublicPartnership) :=
  if p.publiclyTradedNotCorporate then (p.items.map includeAmount).sum + p.disposition751aNet else 0

structure Account where
  columns : List Block
  lossCarry : Nat
  realty : List REIT
  partnerships : List PublicPartnership
  reitPTPCarry : Nat
  cooperativeDPADNotified : Nat
  /-- Independent review of allocation, classification, at-risk
      and suspended losses, all income already reflected in the return,
      and of income attributable to qualified payments. -/
  qualifiedAmountsReconciled : Bool
  deriving Repr, ToJson, FromJson

def valid (p : Account) :=
  let all := (p.columns.flatMap Block.businesses).map Unit.key
  p.qualifiedAmountsReconciled && p.columns.all validBlock &&
    all.eraseDups.length == all.length && p.realty.all (fun v => v.eligibleDaysIn91AroundEx ≤ 91)

structure Public where
  dividends : Nat
  ptpOrdinary : Int
  ptpAfterServiceExclusion : Int
  beforeLoss : Int
  component : Nat
  forNextYear : Nat
  deriving DecidableEq, Repr, ToJson

def fifth (n : Nat) := (n+2)/5

def listed (f : Filing) (ti : Nat) (p : Account) : Public :=
  let reit := (p.realty.map countREIT).sum
  let general := ((p.partnerships.filter (!·.specifiedServices)).map ptp).sum
  let special := ((p.partnerships.filter (·.specifiedServices)).map ptp).sum
  let x := taxPart f ti true special
  let q := reit+general+x
  let y := q-p.reitPTPCarry
  ⟨reit,general,x,q,fifth y.toNat,(-y).toNat⟩

structure Deduction where
  before : Nat
  netCapital : Nat
  allocation : List Component
  business : Nat
  businessLossForward : Nat
  reitAndPTP : Public
  incomeCap : Nat
  underA : Nat
  cooperativeG : Nat
  total : Nat
  deriving DecidableEq, ToJson, Repr

def worksheet (f : Filing) (ti cg : Nat) (p : Account) : Deduction :=
  let rows := p.columns.map (consolidate f ti)
  let profit := positive rows
  let loss := negative rows + p.lossCarry
  let use := min loss profit
  let each := split f ti profit use 0 use rows
  let ordinary := (each.map Component.eligible).sum
  let publicRows := listed f ti p
  let cap := fifth (ti-cg)
  let a := min (ordinary+publicRows.component) cap
  let g := min p.cooperativeDPADNotified (ti-a)
  ⟨ti,cg,each,ordinary,loss-profit,publicRows,cap,a,g,a+g⟩

theorem no_cross_net (f : Filing) (ti cap n : Nat) (p : Account) :
    let base := worksheet f ti cap p
    (worksheet f ti cap {p with lossCarry := n}).reitAndPTP = base.reitAndPTP ∧
      (worksheet f ti cap {p with reitPTPCarry := n}).businessLossForward = base.businessLossForward ∧
      (worksheet f ti cap {p with reitPTPCarry := n}).allocation = base.allocation :=
  ⟨rfl,rfl,rfl⟩

theorem cap_before_cooperative (f : Filing) (ti cg : Nat) (p : Account) :
    let ans := worksheet f ti cg p
    ans.total = ans.underA+ans.cooperativeG ∧ ans.total ≤ ti ∧
      ans.underA ≤ fifth (ti-cg) ∧
      (cg ≥ ti → ans.underA = 0 ∧ ans.total = min p.cooperativeDPADNotified ti) := by
  constructor
  · rfl
  simp only [worksheet,fifth]
  omega

/-- 2025 has neither §199A(i)'s minimum nor the expanded phase-in.
    §199A(i)(3) indexation starts AFTER 2026. No later annual amounts
    should be inferred from a 2025 computation. -/
def minimum2026 (year activeQBI starting : Nat) : Option Nat :=
  if year == 2025 then some starting else if year == 2026 then
    some (if activeQBI ≥ 1000 then max 400 starting else starting) else none

theorem onset (active base : Nat) :
    minimum2026 2025 active base = some base ∧ minimum2026 2026 1000 base = some (max 400 base) ∧
    minimum2026 2026 999 base = some base := by simp [minimum2026]

def agrees (h : Household) (a : Account) :=
  valid a && h.qbi == 0 &&
    (a.realty.map REIT.dividendOrRICReported).sum ≤ h.ordinaryDividends.toNat &&
    (a.realty.map countREIT).sum ≤ (h.ordinaryDividends-h.qualifiedDividends).toNat

end TaxLaw.QBI
