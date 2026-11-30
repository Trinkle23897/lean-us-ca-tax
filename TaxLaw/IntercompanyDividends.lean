import TaxLaw.DomesticDividendRates

namespace TaxLaw.CorporateEarningsLaw
open Lean
open CodeConstructionLaw (Plan Judgments readPlan clause)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

-- 2025 FTB Schedule R, instructions on dividends and Farmer Bros.
-- The printed alternatives below are identified as hypothetical in
-- every dollar finding. The actual §24402 deduction is always zero.
def printedDividendRows (x : ReplacementLaw.PrintedDividend) : List Finding :=
  let p := ReplacementLaw.printedOnly x
  let h := x.periodExcluding1223_4
  let ok := p.isSome
  let days := ReplacementLaw.interval h-h.uncountableDaysInWindow
  let preferred := ok && h.preferredDividendCoversOver366Days
  let large := DRD.held x.excluding1504a4 5001
  let twenty := DRD.held x.excluding1504a4 2000
  let hypothetical := fun applies rate => instructionIf (ok && applies)
    s!"Printed {rate}% would give ${(p.getD (0,0)).1}. Unavailable under Farmer Bros."
  [instructionIf true "Deduction unavailable for 2025. Chapters 2, 2.5 and 3 define the printed tax base.",
   amountIf true 0 ++ reviewIf (!ok) "Printed comparison requires an eligible base and day counts.",
   hypothetical large 100,hypothetical (!large && twenty) 80,hypothetical (!twenty) 70,
   instructionIf ok "Exclude §1504(a)(4) shares from the printed ownership tests.",
   instructionIf (ok && large) "Over 50% by both vote and value.",
   instructionIf (ok && twenty) "At least 20% by both vote and value.",
   instructionIf ok "Apply the printed share-by-share holding and offset exclusions.",
   [clause (ok ∧ ¬preferred ∧ days ≤ 45) False (.instruction "Holding fails within the printed 90-day window.")],
   instructionIf (ok && x.substantiallyRelatedPayments > 0)
     "Remove the related obligation on similar or related property.",
   instructionIf preferred "Preferred dividend covers more than 366 days.",
   [clause preferred False (.days 90)],[clause preferred False (.days 180)],
   [clause ok False (.days days)],
   instructionIf ok "Include disposition day and exclude acquisition day.",
   instructionIf ok "Disregard §1223(4) for this comparison.",
   [clause ok False (.days h.uncountableDaysInWindow)],
   instructionIf ok "The printed amendment starts after the thirtieth day following enactment.",
   instructionIf ok "The two-year grandfather period expired before 2025.",
   instructionIf ok "Historical test required continuous stock ownership from January 1, 1998.",
   instructionIf ok "Historical test required a continuous §246(c)(4) position from that date.",
   instructionIf ok "Identification on the books was due within 30 days of enactment.",
   instructionIf ok "A closed and reopened position broke continuity."]

structure UnitaryReceipt where
  amount : Nat
  sharedCombinedBusiness : Bool
  actuallyCombined : Nat
  wouldCombineInUntaxedYears : Nat
  formedAfterAccrual : Bool
  remainedUntilReceipt : Bool
  deniedByFTBForPrincipalEvasionPurpose : Bool
  amountsDisjointAndVintageVerified : Bool
  deriving Repr, ToJson, FromJson
def unitaryFacts (x : UnitaryReceipt) : Multistate.Dividend :=
  ⟨x.sharedCombinedBusiness,x.formedAfterAccrual,x.remainedUntilReceipt,
    x.deniedByFTBForPrincipalEvasionPurpose,x.amount,x.actuallyCombined+x.wouldCombineInUntaxedYears⟩
def excludeUnitary (x : UnitaryReceipt) : Option Nat :=
  if x.amountsDisjointAndVintageVerified && x.actuallyCombined+x.wouldCombineInUntaxedYears ≤ x.amount
    then some (Multistate.eliminate (unitaryFacts x)) else none
def unitaryRows (x : UnitaryReceipt) : List Finding :=
  let n := excludeUnitary x
  let subsequent := n.isSome && x.formedAfterAccrual
  [optionalAmount n ++ instructionIf (n.getD 0 > 0)
      "Eliminate the indicated amount for each member and §24344. Keep it for §24345." ++
      reviewIf n.isNone "Separate actual and hypothetical unitary earnings by period.",
   instructionIf (subsequent && x.remainedUntilReceipt)
     "The later-formed recipient remained in the group from formation through receipt.",
   amountIf (subsequent && x.deniedByFTBForPrincipalEvasionPurpose) 0,
   amountIf (n.getD 0 > 0) x.wouldCombineInUntaxedYears,
   instructionIf true "FTB may issue regulations to prevent retaxation of previously combined earnings."]
def laterMember (denied : Bool) : UnitaryReceipt := ⟨100000,true,55000,25000,true,true,denied,true⟩
theorem unitary_and_printed_deductions :
    excludeUnitary (laterMember false) = some 80000 ∧ excludeUnitary (laterMember true) = some 0 ∧
    ReplacementLaw.printedOnly ReplacementLaw.invalidated = some (80000,0) := by decide +kernel
theorem distribution_included_once (x : UnitaryReceipt) (v : Nat) (h : excludeUnitary x = some v) :
    v+(x.amount-v) = x.amount := by
  simp only [excludeUnitary] at h
  split at h
  · cases h
    exact (Multistate.dividend_once (unitaryFacts x)).1
  · contradiction

inductive CorporateReceipt where
  | dividends243 (payment : ReceivedLot)
  | disallowed24402 (comparison : ReplacementLaw.PrintedDividend)
  | unitary25106 (payment : UnitaryReceipt)
  deriving Repr, FromJson, ToJson
def deductibleReceipts : CorporateReceipt → Plan Effect
  | .dividends243 x => ⟨"US:243",domesticDividendRows x⟩
  | .disallowed24402 x => ⟨"24402",printedDividendRows x⟩
  | .unitary25106 x => ⟨"25106",unitaryRows x⟩
abbrev shareholderDividendsRule := readPlan deductibleReceipts
theorem shareholderDividends_cases (k : String) (x : CorporateReceipt) (r : Judgments Effect) :
    resolve (shareholderDividendsRule k) x = some r ↔ permits (shareholderDividendsRule k) x r :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
