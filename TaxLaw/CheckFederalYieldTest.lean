import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalEnergyCosts

namespace TaxLaw.CheckFederalYieldTest
open Lean StatutoryCheck

open California (Date)
open CheckFederalEnergyCosts (cents)

-- Apply the latest date permitted by the instrument. For the
-- significant-OID test an issuer/§453(f)(1) debt or stock counts
-- only upon required settlement in cash or other property.
structure Promised where
  latest : Date
  deferredIssuerDebtOrSharesUntil : Option Date
  interestCents : Nat
  deriving Repr, ToJson, FromJson

def dueBy (closingDay : Nat) (p : Promised) :=
  if max p.latest.stamp ((p.deferredIssuerDebtOrSharesUntil.map Date.stamp).getD 0) ≤ closingDay
    then p.interestCents else 0

structure Period where
  close : Date
  hypotheticalIncomeToCloseCents : Nat
  deriving Repr, ToJson, FromJson

structure Yield where
  issued : Date
  matures : Date
  priceCents : Nat
  totalReturnIncludingCouponsCents : Nat
  fullDiscountCents : Nat
  -- YTM is computed separately, disregarding the stock deferral.
  ytm : Nat
  issuanceMonth1274Rate : Nat
  authorizedHigherRate : Option Nat
  unitsPerPercentagePoint : Nat
  periods : List Period
  payments : List Promised
  deriving Repr, ToJson, FromJson

def rate (x : Yield) := max x.issuanceMonth1274Rate (x.authorizedHigherRate.getD 0)
def coupon (x : Yield) (p : Period) := (x.payments.map (dueBy p.close.stamp)).sum
def fifth (x : Yield) := x.issued.stamp+50000

def significant (x : Yield) (p : Period) :=
  let unit := 100*x.unitsPerPercentagePoint
  p.close.stamp > fifth x &&
    p.hypotheticalIncomeToCloseCents*unit > coupon x p*unit + x.priceCents*x.ytm

def high (x : Yield) :=
  fifth x < x.matures.stamp && rate x+5*x.unitsPerPercentagePoint ≤ x.ytm &&
    x.periods.any (significant x)

def excess (x : Yield) := x.ytm - (rate x+6*x.unitsPerPercentagePoint)
def barredNumerator (x : Yield) :=
  min (x.fullDiscountCents*x.ytm) (excess x*x.totalReturnIncludingCouponsCents)

def qualifying (x : Yield) : Prop :=
  (∃ p ∈ x.periods, x.issued.stamp+50000 < p.close.stamp ∧
    coupon x p*(100*x.unitsPerPercentagePoint) + x.priceCents*x.ytm <
      p.hypotheticalIncomeToCloseCents*(100*x.unitsPerPercentagePoint)) ∧
  x.matures.stamp > fifth x ∧
    x.ytm ≥ x.issuanceMonth1274Rate+5*x.unitsPerPercentagePoint ∧
    x.ytm ≥ x.authorizedHigherRate.getD 0 + 5*x.unitsPerPercentagePoint

theorem after_five (x : Yield) : high x = true ↔ qualifying x := by
  simp [high,qualifying,rate,significant,fifth]
  grind

theorem deferred_without_forfeiture (x : Yield) (early : x.ytm ≤ rate x+6*x.unitsPerPercentagePoint) :
    barredNumerator x = 0 := by
  simp [barredNumerator,excess,Nat.sub_eq_zero_of_le early]

structure Exchange where
  sameObligor : Bool
  formerAHYDO : Bool
  predecessorExemptInChain : Bool
  contingent871h4IgnoringD : Bool
  related108e4 : Bool
  priceBy1273b1to3Or1274b3 : Bool
  cancellationIncomeCents : Nat
  recomputedAfterCancellation : Option Yield
  deriving Repr, ToJson, FromJson

def candidate (x : Yield) (r : Exchange) :=
  20080901 ≤ x.issued.stamp && x.issued.stamp ≤ 20101231 &&
    r.sameObligor && (!r.formerAHYDO || r.predecessorExemptInChain) &&
    !r.contingent871h4IgnoringD && !r.related108e4

def in2010 (x : Yield) (r : Exchange) :=
  x.issued.year == 2010 && candidate x r && r.priceBy1273b1to3Or1274b3

def needsPrice (x : Yield) (r : Exchange) :=
  in2010 x r && !r.recomputedAfterCancellation.any (fun q =>
    q.priceCents == x.priceCents+r.cancellationIncomeCents && q.unitsPerPercentagePoint != 0 &&
    q.issued == x.issued && q.matures == x.matures)

def suspended (x : Yield) (r : Exchange) :=
  (candidate x r && x.issued.stamp ≤ 20091231) ||
  (in2010 x r && r.recomputedAfterCancellation.any (!high ·))

inductive Issuer where
  | cCorp | sCorpPeriod | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure Instrument where
  debtor : Issuer
  terms : Yield
  predecessor : Option Exchange
  transition7202c2Of1989 : Bool
  financingCommitmentRevProc200851 : Bool
  deriving Repr, ToJson, FromJson

def candidateDebt (x : Instrument) :=
  x.debtor == .cCorp && x.terms.issued.stamp > 19890710 &&
    !x.transition7202c2Of1989 && !x.financingCommitmentRevProc200851

def restricted (x : Instrument) :=
  candidateDebt x && high x.terms && !(x.predecessor.any (suspended x.terms))

def highDebt (x : Instrument) : Prop :=
  qualifying x.terms ∧ x.debtor = .cCorp ∧ x.terms.issued.stamp > 19890710 ∧
    x.transition7202c2Of1989 = false ∧ x.financingCommitmentRevProc200851 = false ∧
    ∀ s ∈ x.predecessor, suspended x.terms s = false

theorem debt_during_c_period (x : Instrument) : restricted x = true ↔ highDebt x := by
  cases e : x.predecessor <;> simp [restricted,highDebt,candidateDebt,after_five,e] <;> grind

def exampleYield : Yield :=
  ⟨⟨2020,4,10⟩,⟨2030,4,10⟩,1000000,1500000,750000,1000,300,none,100,
    [⟨⟨2025,5,1⟩,100001⟩],[⟨⟨2025,4,18⟩,some ⟨2025,6,1⟩,5000⟩]⟩

theorem latest_payment_and_threshold :
    high exampleYield ∧ barredNumerator exampleYield = 150000000 ∧
    high {exampleYield with periods := [⟨⟨2025,5,1⟩,100000⟩]} = false ∧
    high {exampleYield with payments := [⟨⟨2025,4,18⟩,none,5000⟩]} = false ∧
    high {exampleYield with ytm := 800} ∧ barredNumerator {exampleYield with ytm := 800} = 0 ∧
    high {exampleYield with ytm := 799} = false := by decide +kernel

end TaxLaw.CheckFederalYieldTest
