import TaxLaw.AdjustedFranchiseRates

namespace TaxLaw.StateProcedureLaw
open California (Date)

-- Split at calendar-year and half-year boundaries. Reuse the ordinary
-- compounding schedule with the corporate refund rate when §19521(a)
-- requires it. Accrual includes the first day, excludes the stopping day.
def adjustedRefundSpans (taxpayer : AccountType) (first stop : Date) : Option (List Reciprocal.Span) := do
  let ordinary ← personalSpans first stop
  if taxpayer == .personal then return ordinary
  let intervals := (List.range (stop.year + 1 - first.year)).flatMap fun offset =>
    [Date.mk (first.year + offset) 1 1,Date.mk (first.year + offset) 7 1]
  guard (ordinary.length == intervals.length)
  (ordinary.zip intervals).mapM fun (s,d) => do
    let rate ← publishedRateBP d (d.stamp ≥ 20020701)
    return {s with annualBP := rate}
def adjustedRefundInterest (account : AccountType) (amount : Nat) (first stop : Date) :=
  (adjustedRefundSpans account first stop).map (Reciprocal.interestCents amount)
set_option maxRecDepth 20000 in
theorem different_credit_rates :
    adjustedRefundInterest .personal 36500 ⟨2025,6,30⟩ ⟨2025,7,2⟩ = some 15 ∧
    adjustedRefundInterest .corporation 36500 ⟨2025,6,30⟩ ⟨2025,7,2⟩ = some 9 := by
  decide +kernel
end TaxLaw.StateProcedureLaw
