import TaxLaw.Transfers

namespace TaxLaw.LevyAuthority
def rollCents (valueCents combinedPpm : Nat) := valueCents * combinedPpm / 1000000
def localCents (ordered : Bool) (c : Nat) := if ordered then c-c%2 else c
end TaxLaw.LevyAuthority
namespace TaxLaw.CountyCharge
open Lean
open California.Property
open LevyAuthority

/-- §2152 permits a combined rate. When separately extended,
    each entered tax discards its own sub-cent. §2152.5 orders
    govern the affected items on the roll. -/
def truncate (even : Bool) (value rate : Nat) :=
  localCents even (rollCents value rate)

theorem fraction (value rate : Nat) :
    let n := value * rate
    let cents := truncate false value rate
    1000000*cents ≤ n ∧ n < 1000000*(cents+1) := by
  simp only [truncate,localCents,rollCents,Bool.false_eq_true,ite_false]
  omega

theorem ordered (value rate : Nat) :
    let n := value * rate
    let cents := truncate true value rate
    cents%2 = 0 ∧ 1000000*cents ≤ n ∧ n < 1000000*(cents+2) := by
  simp only [truncate,rollCents,localCents,ite_true]
  omega

def adValorem (v : Nat) (debtRates : List Nat) (combine even : Bool) :=
  if combine then truncate even v (10000+debtRates.sum)
  else truncate even v 10000 + (debtRates.map (truncate even v)).sum

-- In a combined extension the split is a bookkeeping convention.
-- Residual cents belong to the additional debt portion. Direct
-- entries have already been individually classified and approved.
def enter (original : Bill) (debtRates charges : List Nat) (combine even : Bool) : Bill :=
  let v := original.taxableCents
  let tax := adValorem v debtRates combine even
  let basic := truncate even v 10000
  let direct := (charges.map (localCents even)).sum
  {original with basicCents := basic, debtCents := tax-basic, directCents := direct, totalCents := tax+direct}

theorem combined_bounds (v a b : Nat) (even : Bool) :
    let parts := truncate even v a + truncate even v b
    let combined := truncate even v (a+b)
    parts ≤ combined ∧ combined ≤ parts + (if even then 2 else 1) := by
  simp only [truncate,localCents,rollCents,Nat.mul_add]
  cases even <;> simp <;> omega

theorem no_double_cents (row : Bill) (rates charges : List Nat) (combine even : Bool) :
    let p := enter row rates charges combine even
    p.totalCents = p.basicCents + p.debtCents + p.directCents ∧
    p.taxableCents = row.taxableCents ∧ p.exemptCents = row.exemptCents := by
  have h := (combined_bounds row.taxableCents 10000 rates.sum even).1
  simp only [enter,adValorem,and_true]
  split <;> omega

/-- Default annual estimate. Treat the supplied debt rate as
    one aggregate and use the permitted combined extension.
    The county-specific interface can supply individual rates. -/
def secured (p : RealProperty) := enter (bill p) [p.approvedDebtRatePPM] [p.directAssessmentCents] true false

theorem roll_amount (p : RealProperty) :
    let b := secured p
    b.totalCents = b.taxableCents * (10000+p.approvedDebtRatePPM) / 1000000 + p.directAssessmentCents ∧
    b.exemptCents + b.taxableCents = b.assessedCents := by
  refine ⟨?_,base_accounted p⟩
  simp [secured,enter,adValorem,truncate,rollCents,localCents]
end TaxLaw.CountyCharge
