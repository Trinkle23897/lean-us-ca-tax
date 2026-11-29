import TaxLaw.AfterWithdrawal
namespace TaxLaw.EnterpriseLaw
open Lean
structure FinalPeriod where
    cessationOrFormalEnd : California.Date
    exemptFrom23332aBy23222a : Bool
    formalEndDuringThatYear : Bool
    mergerConsolidationOrReorganization23251 : Bool
    monthsEntirelyBeforeFormalEnd : Nat
    monthsInIncomeYear : Nat
    wholePrecedingTaxAtRate : Nat
    minimum : Nat
    deriving Repr,ToJson,FromJson
inductive LastCharge where
    | outsideEarlyRule
    | noAbatementOrRefundForReorganizationMinimumUnoffsettable (floor : Nat)
    | unoffsettableFloorFinalFraction (floor numerator denominator : Nat)
    | mustUse23151_1Or23153Or23181Or23183
    deriving Repr,ToJson,DecidableEq
def historical (e : FinalPeriod) :=
   e.cessationOrFormalEnd.year < 1973 && e.formalEndDuringThatYear && !e.exemptFrom23332aBy23222a
def lastCharge (e : FinalPeriod) : Option LastCharge :=
  if !e.cessationOrFormalEnd.valid then none
  else if 1973 ≤ e.cessationOrFormalEnd.year then some .mustUse23151_1Or23153Or23181Or23183
  else if !historical e then some .outsideEarlyRule
  else if e.mergerConsolidationOrReorganization23251 then
    some (.noAbatementOrRefundForReorganizationMinimumUnoffsettable e.minimum)
  else if e.monthsInIncomeYear == 0 then none
  else some (.unoffsettableFloorFinalFraction e.minimum
     (max (e.minimum*e.monthsInIncomeYear)
          (min (e.wholePrecedingTaxAtRate*e.monthsInIncomeYear)
               (e.wholePrecedingTaxAtRate*e.monthsEntirelyBeforeFormalEnd)))
     e.monthsInIncomeYear)
def LastMeasure (e : FinalPeriod) (q : LastCharge) :=
    let modern := e.cessationOrFormalEnd.year ≥ 1973
    let old := ¬modern ∧ e.formalEndDuringThatYear ∧ ¬e.exemptFrom23332aBy23222a
    e.cessationOrFormalEnd.valid ∧ match q with
      | .outsideEarlyRule => ¬modern ∧ ¬old
      | .mustUse23151_1Or23153Or23181Or23183 => modern
      | .noAbatementOrRefundForReorganizationMinimumUnoffsettable m =>
         old ∧ e.mergerConsolidationOrReorganization23251 ∧ m = e.minimum
      | .unoffsettableFloorFinalFraction m n d =>
         old ∧ ¬e.mergerConsolidationOrReorganization23251 ∧ m = e.minimum ∧
          d > 0 ∧ d = e.monthsInIncomeYear ∧
          n = max (m*d) (min (d*e.wholePrecedingTaxAtRate)
                              (e.monthsEntirelyBeforeFormalEnd*e.wholePrecedingTaxAtRate))
theorem sunset_of_proration (e : FinalPeriod) (o : LastCharge) :
   lastCharge e = some o ↔ LastMeasure e o := by
   cases o <;> simp only [lastCharge,historical,LastMeasure] <;> grind
end TaxLaw.EnterpriseLaw
