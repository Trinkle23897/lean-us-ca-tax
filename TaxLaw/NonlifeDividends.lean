import TaxLaw.SmallNonlifeElection

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open California (Date)

-- Direct exempt interest and ordinary DRDs are already split at the
-- acquisition cutoff. For a single 100% dividend pool, trace both
-- dates and the gain already lost by the paying insurer.
structure NonlifeProration where
  taxableYearExemptInterest : Nat
  ordinary243And245 : Nat
  earlierDirectExempt : Nat := 0
  earlierOrdinary : Nat := 0
  hundredPctDividend : Nat := 0
  foreignRecipientWouldQualifyButFor1504 : Bool := false
  payorInsurance : Bool := false
  payorProratedEPBeforeFederalTax : Nat := 0
  noninsurerAttributed : Nat := 0
  payerDeductionDecreaseOrIncomeIncreaseCents : Nat := 0
  underlyingAcquisition : Date := ⟨1986,8,8⟩
  affiliatedFirst : Date := ⟨1986,8,8⟩
  policy264CashValueIncrease : Nat := 0
  deriving Repr, ToJson, FromJson
def earliestProration : Date := ⟨1986,8,8⟩
def deemedProrationDate (x : NonlifeProration) :=
  if x.underlyingAcquisition.stamp > x.affiliatedFirst.stamp then x.underlyingAcquisition else x.affiliatedFirst
def attributedOrdinary (x : NonlifeProration) := x.ordinary243And245-x.earlierOrdinary
def attributedFullDividend (x : NonlifeProration) :=
  if (deemedProrationDate x).stamp < earliestProration.stamp then 0
  else if x.payorInsurance then min x.hundredPctDividend x.payorProratedEPBeforeFederalTax
  else x.noninsurerAttributed
def insurerDividendProration (x : NonlifeProration) :=
  25 * attributedFullDividend x - (if x.payorInsurance then x.payerDeductionDecreaseOrIncomeIncreaseCents else 0)
def reducedLoss832 (x : NonlifeProration) :=
  25*(x.taxableYearExemptInterest-x.earlierDirectExempt+attributedOrdinary x+x.policy264CashValueIncrease) +
    insurerDividendProration x
def prorationComplete (x : NonlifeProration) :=
  x.earlierDirectExempt ≤ x.taxableYearExemptInterest && x.earlierOrdinary ≤ x.ordinary243And245 &&
    x.noninsurerAttributed ≤ x.hundredPctDividend && x.underlyingAcquisition.valid && x.affiliatedFirst.valid &&
    (deemedProrationDate x).year ≤ 2025

def lossProrationRows (valid : Bool) (x : NonlifeProration) : List Finding :=
  let ok := valid && prorationComplete x
  let full := ok && x.hundredPctDividend > 0
  let paid := full && x.payorInsurance
  let di := amountIf ok
  [centsIf ok (reducedLoss832 x),di (x.taxableYearExemptInterest-x.earlierDirectExempt),
   di (attributedOrdinary x+attributedFullDividend x),di (attributedOrdinary x),di (attributedFullDividend x),
   di x.policy264CashValueIncrease,ratioIf ok 525 2100,
   di (x.earlierDirectExempt+x.earlierOrdinary),
   dateIf full (deemedProrationDate x),dateIf full x.underlyingAcquisition,dateIf full x.affiliatedFirst,
   instructionIf ok "Trace the exempt interest and dividend deductions.",
   instructionIf ok "Include §103 interest and qualifying §243 or §245 dividends.",
   amountIf full x.hundredPctDividend,
   instructionIf (full && x.foreignRecipientWouldQualifyButFor1504) "Treat as a 100% dividend under the foreign recipient rule.",
   centsIf paid (insurerDividendProration x),instructionIf paid "Prorated earnings and profits are exhausted first.",
   amountIf paid (min x.hundredPctDividend x.payorProratedEPBeforeFederalTax),
   amountIf paid x.payorProratedEPBeforeFederalTax]

def datedDividend (augustDay : Nat) : NonlifeProration :=
  {taxableYearExemptInterest := 8000,ordinary243And245 := 0,hundredPctDividend := 62000,
   payorInsurance := true,payorProratedEPBeforeFederalTax := 24000,
   payerDeductionDecreaseOrIncomeIncreaseCents := 180000,
   underlyingAcquisition := ⟨1985,4,2⟩,affiliatedFirst := ⟨1986,8,augustDay⟩}
theorem later_group_date_controls :
    reducedLoss832 (datedDividend 7) = 200000 ∧ reducedLoss832 (datedDividend 8) = 620000 ∧
    reducedLoss832 {datedDividend 8 with payerDeductionDecreaseOrIncomeIncreaseCents := 680000} = 200000 := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
