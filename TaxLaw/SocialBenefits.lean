import California.SpecialIncome
import TaxCode.Individual.A.AGI
import TaxLaw.LoanRounding

namespace TaxLaw.Benefits
open TaxCode.Individual Lean

/-- Pub. 915 worksheets 2 and 3. Previously reported benefits (line 7)
    and the basis updated after any earlier elections (line 20 or 13)
    are distinct. Line 1 includes previous back payments exactly once. -/
structure Prior where
  year : Nat
  filing : Filing
  apartAllYear : Bool
  regularAndPriorPaymentsNet : Int
  nowAllocated : Nat
  filedAGI : Int
  worksheetExclusions : Nat
  exemptInterest : Nat
  originallyTaxable : Nat
  taxableAfterPriorElections : Nat
  deriving Repr, FromJson, ToJson

structure Election where
  paymentDatesAndPriorReturnsConfirmed : Bool
  years : List Prior
  deriving Repr, FromJson, ToJson

def allocated (e : Election) := (e.years.map Prior.nowAllocated).sum

def valid (e : Election) (h : Household) : Bool :=
  e.paymentDatesAndPriorReturnsConfirmed && !e.years.isEmpty && h.iraContributions == 0 &&
    decide (allocated e ≤ h.socialSecurity.toNat) &&
    (e.years.map Prior.year).eraseDups.length == e.years.length &&
    e.years.all fun p =>
      decide (1984 ≤ p.year ∧ p.year < 2025 ∧ p.nowAllocated > 0 ∧
        p.originallyTaxable ≤ p.taxableAfterPriorElections ∧
        p.taxableAfterPriorElections ≤ p.regularAndPriorPaymentsNet.toNat)

def refigured40 (p : Prior) : Int :=
  let b := max 0 (p.regularAndPriorPaymentsNet + p.nowAllocated)
  let m := p.filedAGI + p.worksheetExclusions + p.exemptInterest - p.originallyTaxable
  let lo := A.baseAmount p.filing p.apartAllYear
  if p.year < 1994 then min (20*b) (max 0 (20*(m-lo) + 10*b))
  else A.taxableSS40 lo (A.adjustedBaseAmount p.filing p.apartAllYear) b m

def increase40 (p : Prior) : Int :=
  max 0 (refigured40 p - 40*(p.taxableAfterPriorElections : Int))

def alternate40 (e : Election) (h : Household) (apart : Bool) (base : Int) :=
  A.taxableSS40 (A.baseAmount h.filing apart) (A.adjustedBaseAmount h.filing apart)
    (max 0 (h.socialSecurity - allocated e)) (A.magi86 h base) +
    (e.years.map increase40).sum

/-- Worksheet 4 compares this year's line 6b. Never reopen a prior return.
    Treat the input as a request to check the election if beneficial. -/
def taxable (e : Election) (h : Household) (apart : Bool) (base : Int) :=
  min (A.taxableSocialSecurityGiven h apart base)
      (roundDollar (alternate40 e h apart base) 40)

def steps (h : Household) (apart : Bool) : Option Election → A.AgiSteps
  | none =>
    let s := A.agiSteps h apart
    let sli := LoanRounding.forHousehold h s.magi221
    {s with sli, agi := s.magi221 - sli}
  | some e =>
    let base := A.agiBase h
    let ss := taxable e h apart base
    let m := base + ss
    let sli := LoanRounding.forHousehold h m
    {base, ss, ss0 := ss, magi219 := m, ira := 0, magi221 := m, sli, agi := m - sli}

end TaxLaw.Benefits
