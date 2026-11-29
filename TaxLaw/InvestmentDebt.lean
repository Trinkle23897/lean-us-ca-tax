import TaxLaw.HomeFinance
import TaxLaw.Capital

/-! IRC §163(d) is distinct from §1411. Exclude passive §469 entries
    and separately trace expenses before using the four limitation accounts. -/
namespace TaxLaw.Interest
open Lean TaxCode.Individual

def property (portfolio469e1 business passive material : Bool) : Bool :=
  portfolio469e1 || (business && !passive && !material)

def forInvestment (otherwiseAllowed properAllocation qualifiedHome included469 : Bool)
    (interest shortSaleAmount : Nat) :=
  if otherwiseAllowed && properAllocation && !qualifiedHome && !included469
    then interest + shortSaleAmount else 0

theorem no_duplication (a p q r : Bool) (i s : Nat) :
    ((q = true ∨ r = true) → forInvestment a p q r i s = 0) ∧
    (forInvestment true true false false i s = i+s) := by
  simp [forInvestment]; grind

structure Portfolio where
  grossExcludingGain : Nat
  qualifiedDividends : Nat
  netGain : Nat
  netCapitalGain : Nat
  allowedNonInterestExpenses : Nat
  deriving DecidableEq, Repr, ToJson, FromJson

def capital (p : Portfolio) := min p.netGain p.netCapitalGain

structure Election where
  gains : Nat := 0
  dividends : Nat := 0
  deriving DecidableEq, Repr, ToJson, FromJson

def Election.total (x : Election) := x.gains + x.dividends
-- 4952 line 4g default ordering. California 3526 includes all dividends.
def defaultElection (p : Portfolio) (n : Nat) : Election :=
  ⟨min n (capital p), min (n-capital p) p.qualifiedDividends⟩

def limitNII (p : Portfolio) (e : Election) : Nat :=
  (p.grossExcludingGain-p.qualifiedDividends + (p.netGain-capital p) + e.total)
    - p.allowedNonInterestExpenses

/-- California election is independent. Federal AMT line 4g cannot
    exceed either regular line 4g or the AMT capital and dividend pool. -/
theorem default_order (p : Portfolio) (n : Nat) :
    let e := defaultElection p n
    e.total = min n (capital p+p.qualifiedDividends) ∧
    (e.dividends > 0 → e.gains = capital p) := by
  simp only [defaultElection,Election.total]; omega

structure Limitation where
  election : Election
  adjustedNet : Nat
  allowed : Nat
  next : Nat
  deriving DecidableEq, Repr, ToJson

def applyLimit (p : Portfolio) (e : Election) (current prior : Nat) : Limitation :=
  let k := limitNII p e
  ⟨e,k,min (current+prior) k,current+prior-k⟩

theorem carries (p : Portfolio) (e : Election) (c i : Nat) :
    let y := applyLimit p e c i
    y.allowed + y.next = c+i ∧ y.allowed ≤ limitNII p e ∧
    (y.next > 0 ↔ limitNII p e < c+i) := by
  simp only [applyLimit]; omega

theorem no_other_income (p : Portfolio) (div : p.qualifiedDividends ≤ p.grossExcludingGain) :
    limitNII p ⟨capital p,p.qualifiedDividends⟩ =
      p.grossExcludingGain+p.netGain-p.allowedNonInterestExpenses := by
  simp only [limitNII,capital,Election.total]; omega

structure Sides (α : Type) where
  us : α
  usAMT : α
  ca : α
  caAMT : α
  deriving DecidableEq, Repr, ToJson, FromJson

def every (x : α) : Sides α := ⟨x,x,x,x⟩

def balancesForNext (l : Sides Limitation) : Sides Nat :=
  ⟨l.us.next,l.usAMT.next,l.ca.next,l.caAMT.next⟩

structure Margin where
  income : Sides Portfolio
  current : Sides Nat
  prior : Sides Nat
  regularElection : Election
  federalAMTElection : Election
  stateElected : Nat
  stateAMTElected : Nat
  deriving ToJson, FromJson, Repr

def validElection (p : Portfolio) (e : Election) : Bool :=
  e.gains ≤ capital p && e.dividends ≤ p.qualifiedDividends &&
    p.qualifiedDividends ≤ p.grossExcludingGain

def allowedMargin (m : Margin) : Bool :=
  let a := m.income
  validElection a.us m.regularElection && validElection a.usAMT m.federalAMTElection &&
    m.federalAMTElection.total == min m.regularElection.total (capital a.usAMT + a.usAMT.qualifiedDividends) &&
    a.ca.qualifiedDividends == 0 && a.caAMT.qualifiedDividends == 0 &&
    m.stateElected ≤ capital a.ca && m.stateAMTElected ≤ capital a.caAMT

def accounts (m : Margin) : Sides Limitation :=
  let a := m.income
  let c := m.current
  let k := m.prior
  ⟨applyLimit a.us m.regularElection c.us k.us,
   applyLimit a.usAMT m.federalAMTElection c.usAMT k.usAMT,
   applyLimit a.ca ⟨m.stateElected,0⟩ c.ca k.ca,
   applyLimit a.caAMT ⟨m.stateAMTElected,0⟩ c.caAMT k.caAMT⟩

def calculateMargin (m : Margin) : Except String (Sides Limitation) :=
  if allowedMargin m then .ok (accounts m)
  else .error "Review Form 4952 and FTB 3526 elections and qualified dividends"

theorem independent_accounts (x : Margin) (y : Nat) :
    let a := accounts x
    let b := accounts {x with stateElected := y}
    a.us = b.us ∧ a.usAMT = b.usAMT ∧ a.caAMT = b.caAMT ∧
    b.ca.allowed + (balancesForNext b).ca = x.current.ca + x.prior.ca := by
  exact ⟨rfl,rfl,rfl,(carries _ _ _ _).1⟩

def afterElection (s : TaxCode.Forms.ScheduleD.Inputs) (x : Election) :=
  {s with qd := s.qd-x.dividends, ncg0 := s.ncg0-x.gains}

theorem loses_preference (s : TaxCode.Forms.ScheduleD.Inputs) (x : Election)
    (g : x.gains ≤ s.ncg0) (d : x.dividends ≤ s.qd) :
    let t := afterElection s x
    t.ti = s.ti ∧ 0 ≤ t.qd ∧ 0 ≤ t.ncg0 ∧
      t.ncg0+t.qd+x.total = s.ncg0+s.qd := by
  simp only [afterElection,Election.total,true_and]; omega

/-- Restricted automatic tracing. All taxable interest, dividends and
    ordinary investment gains on the return belong to this portfolio.
    Same bases, no other portfolio expenses, no business use. -/
structure Broker where
  current : Nat
  prior : Sides Nat
  electedUS : Nat
  electedCA : Nat
  tracedTaxablePortfolioOnlyAndTimely : Bool
  deriving Repr, ToJson, FromJson

def brokerMargin (b : Broker) (h : Household) : Margin :=
  let g := Capital.Gains.mk h.shortTermGains h.longTermGains
  let p := Portfolio.mk (h.taxableInterest+h.ordinaryDividends).toNat h.qualifiedDividends.toNat
    (g.short+g.long).toNat g.ncg.toNat 0
  let ca := {p with qualifiedDividends := 0}
  let elect := defaultElection p b.electedUS
  ⟨⟨p,p,ca,ca⟩,every b.current,b.prior,elect,elect,b.electedCA,b.electedCA⟩

def broker (b : Broker) (h : Household) : Except String (Sides Limitation) := do
  let m := brokerMargin b h
  if !b.tracedTaxablePortfolioOnlyAndTimely || m.regularElection.total != b.electedUS ||
      h.qualifiedDividends > h.ordinaryDividends then
    throw "Review taxable investment portfolio, eligible elections and timing"
  calculateMargin m

def stateItems (c : California.ItemInputs) (m : Sides Limitation) :=
  {c with
    otherBeforeLimit := c.otherBeforeLimit + m.ca.allowed,
    otherProtectedFederal := c.otherProtectedFederal + m.us.allowed,
    investmentAMTDifference := (m.ca.allowed : Int)-m.caAMT.allowed}

theorem state_addback (c : California.ItemInputs) (m : Sides Limitation) :
    let a := stateItems c m
    (a.otherBeforeLimit:Int) - a.investmentAMTDifference = (c.otherBeforeLimit:Int) + m.caAMT.allowed ∧
    a.otherProtectedFederal = c.otherProtectedFederal + m.us.allowed := by
  simp only [stateItems,and_true]; omega

end TaxLaw.Interest
