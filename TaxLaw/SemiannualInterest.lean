import TaxLaw.EstateOfficer
namespace TaxLaw.LiteralLaw
open Lean
open California (Date)
inductive ReferenceRate where
  | underpayment6621 (year month : Nat)
  | firstBondEquivalent13WeekAuction (year month : Nat)
  | julyFirst1991
  deriving Repr,DecidableEq,ToJson,FromJson
def rateOrigin (undue : Bool) (d : Date) : ReferenceRate :=
  let year := if d.month < 7 then d.year - 1 else d.year
  let month := if d.month < 7 then 7 else 1
  if undue then .underpayment6621 year month
  else if 19910701 ≤ d.stamp && d.stamp ≤ 19920630 then .julyFirst1991
  else .firstBondEquivalent13WeekAuction year month
-- Nonnegative market rate in basis points, truncated only BELOW
-- one basis point. This preserves every half-percent rounding break.
structure RateInput where
  paymentToState : Bool
  periodContaining : Date
  sourced : ReferenceRate
  rateBps : Nat
  principalCents : Nat
  accountedMonthsOrFractionsSameRate : Nat
  deriving Repr,ToJson,FromJson
def ratesAgree (q : RateInput) :=
  q.periodContaining.valid && q.sourced == rateOrigin q.paymentToState q.periodContaining
def annualRate (q : RateInput) :=
  if q.paymentToState then Insurers.underpaymentBP q.rateBps else Insurers.refundBP q.rateBps
structure SimpleInterest where
  basisPointsPerYear : Nat
  monthlyDenominator : Nat
  interestCentsNumerator : Nat
  deriving Repr,DecidableEq,ToJson
def interestBase (q : RateInput) : SimpleInterest :=
  let rate := annualRate q
  ⟨rate,120000,q.principalCents*rate*q.accountedMonthsOrFractionsSameRate⟩
def interestTerms (q : RateInput) := if ratesAgree q then some (interestBase q) else none
def InterestFormula (q : RateInput) (y : SimpleInterest) :=
  q.periodContaining.valid ∧ q.sourced = rateOrigin q.paymentToState q.periodContaining ∧
  y.basisPointsPerYear = (if q.paymentToState then q.rateBps+300 else ((q.rateBps+50)/100)*100) ∧
  y.monthlyDenominator = 12*10000 ∧
  y.interestCentsNumerator = q.principalCents*y.basisPointsPerYear*q.accountedMonthsOrFractionsSameRate
theorem modified_rate (q : RateInput) (y : SimpleInterest) :
    interestTerms q = some y ↔ InterestFormula q y := by
  unfold interestTerms;cases y
  simp [ratesAgree,interestBase,InterestFormula,annualRate,Insurers.refundBP,Insurers.underpaymentBP];grind
theorem simple_never_compounds (q : RateInput) (m n : Nat) :
    (interestBase {q with accountedMonthsOrFractionsSameRate:=m+n}).interestCentsNumerator =
    (interestBase {q with accountedMonthsOrFractionsSameRate:=m}).interestCentsNumerator +
    (interestBase {q with accountedMonthsOrFractionsSameRate:=n}).interestCentsNumerator := by
  simp [interestBase,annualRate,Nat.mul_add]
theorem halfway_up (k : Nat) :
    Insurers.refundBP (100*k+50) = 100*(k+1) ∧ Insurers.refundBP (100*k+49) = 100*k := by
  unfold Insurers.refundBP;omega
end TaxLaw.LiteralLaw
