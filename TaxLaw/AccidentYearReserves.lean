import TaxLaw.SmallNonlifeElection

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open Insurers (Accident Reserves Line)

def longPaymentLine : Line → Bool
  | .commercialAuto | .medicalMade | .medicalOccurrence | .multiplePeril | .otherMade | .otherOccurrence
  | .personalAuto | .productMade | .productOccurrence | .compensation | .longComposite => true
  | _ => false
structure ReserveLineYear where
  valuing : Accident
  otherLines : List Accident
  allocatedReinsuranceAndLineBasisConfirmed : Bool
  statementDiscountPresent : Bool
  amountsPaid789 : Nat
  regularYearTenTail : Nat
  projectionYearAfterAccident : Nat
  deriving Repr, ToJson, FromJson

-- Express the hypothetical payment in thirds to avoid rounding the
-- three-year average. The actual return uses the published factors.
def longTailThirds (tail total789 year : Nat) :=
  let remaining := 3*tail - total789*(year-10)
  if year < 10 || year > 24 then 0
  else if year == 24 then remaining else min remaining total789
theorem final_payment_clears_balance (tail total789 : Nat) :
    longTailThirds tail total789 24 + min (14*total789) (3*tail) = 3*tail := by
  simp [longTailThirds]
  omega

def reserveLineRows (x : ReserveLineYear) : List Finding :=
  let a := x.valuing
  let yr := a.accidentYear
  let r := Insurers.officialReserves a
  let all := (Insurers.lossTables (a :: x.otherLines)).toOption
  let restored := a.undiscountedIfDeterminedFromStatement
  let ok := all.isSome && x.allocatedReinsuranceAndLineBasisConfirmed &&
    (!restored.isSome || x.statementDiscountPresent)
  let long := ok && longPaymentLine a.lineOfBusiness
  let health := ok && a.lineOfBusiness == .accidentHealthExceptDisability
  let short := ok && !long && !health
  let gross := restored.getD a.annualStatementLosses
  let rate := ratioIf (ok && yr == 2025) 357 10000
  let table := ratioIf ok r.factorMillionths 1000000
  let tell := instructionIf ok
  [centsIf ok (((all.getD []).map Reserves.discountedLossCents).sum) ++
     reviewIf (!ok) "Check annual statement, supported gross restoration, year, line, composite method and duplicates.",
   centsIf ok r.discountedLossCents,amountIf ok gross,rate,table,
   amountIf ok a.annualStatementLosses ++ instructionIf (ok && r.cappedAtStatement) "Cap reached.",
   countIf ok yr,rate,table,tell "Determine undiscounted unpaid losses.",
   amountIf ok a.annualStatementLosses,
   instructionIf (ok && restored.isSome) "Both restoration requirements met.",
   instructionIf x.statementDiscountPresent "The statement uses discounting.",
   instructionIf restored.isSome "Amount of discount disclosed on or with the statement.",
   amountIf (ok && restored.isSome) gross,
   rate,tell "Secretary uses the corporate bond yield curve over 60 months.",
   countIf (ok && yr ≥ 1987) (1987+5*((yr-1987)/5)),
   tell "Use the pattern for the determination year.",tell "Aggregate experience across insurer statements.",
   tell "Use the most recent January 1 data.",tell "Treat payment as mid-year.",
   tell "Apply the statutory pattern for the line.",tell "Match accident year and line.",
   table,countIf short 3,countIf long 10,
   instructionIf short "Split the post-first-year balance equally between years two and three.",
   countIf long 24,shareIf (long && x.projectionYearAfterAccident ≥ 10 && x.projectionYearAfterAccident ≤ 24)
     (longTailThirds x.regularYearTenTail x.amountsPaid789 x.projectionYearAfterAccident) 3,
   countIf (ok && yr ≥ 1987) (1987+5*((yr-1987)/5)),
   tell "Apply §846(e) definitions.",countIf ok yr,tell "Include unpaid loss adjustment expenses.",
   tell "Use the required NAIC statement filed with the state.",
   tell "Use statement categories and combine multiple perils.",
   instructionIf (ok && a.lineOfBusiness == .multiplePeril)
     "Farmowners, homeowners, commercial, ocean marine, aircraft, boiler and machinery.",
   instructionIf health "Special health or accident rule, excluding credit disability.",
   instructionIf true "Disability income requires §807(d) with the taxpayer's mortality or morbidity experience.",
   instructionIf health "Mid-year following the accident year.",
   tell "Apply prescribed adjustments.",tell "Allocate reinsurance.",
   instructionIf true "Non-calendar taxpayers require the applicable fiscal-year adjustment."]

def compensationLedger : ReserveLineYear :=
  ⟨Insurers.accidental true 90000,[⟨.compensation,2025,false,100000,none,0⟩],true,true,2500,15000,24⟩
theorem compensation_ceiling_and_tail :
    (Insurers.officialReserves compensationLedger.valuing).discountedLossCents = 9000000 ∧
    (Insurers.officialReserves (Insurers.accidental true)).discountedLossCents = 9125790 ∧
    (Insurers.officialReserves (Insurers.accidental false)).discountedLossCents = 8780650 ∧
    longTailThirds 15000 2500 24 = 10000 := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
