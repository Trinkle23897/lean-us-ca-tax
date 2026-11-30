import TaxLaw.IndividualClaimClocks
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)

-- Direction is from the account with the overpayment to the account
-- with the deficiency. §19110(a) and (b) have distinct lists.
inductive TaxpayerPair where
  | same | trustToGrantor | trustToBeneficiary | estateToBeneficiary
  | parentToChild | parentToChildsSpouse | spouseToSpouse
  | grantorToTrust | beneficiaryToTrust | beneficiaryToEstate | childToParent
  | childsSpouseToParent | childToSpouse | beneficiaryToSpouse | other
  deriving Repr, DecidableEq, ToJson, FromJson
def forward19110 (p : TaxpayerPair) :=
  [.trustToGrantor,.trustToBeneficiary,.estateToBeneficiary,.parentToChild,
   .parentToChildsSpouse,.spouseToSpouse,.childToSpouse,.beneficiaryToSpouse].contains p
def reverse19110 (p : TaxpayerPair) :=
  [.grantorToTrust,.beneficiaryToTrust,.beneficiaryToEstate,.childToParent,
   .childsSpouseToParent,.childToSpouse,.beneficiaryToSpouse].contains p
structure ChangedIncomeItem where
  clock : IncomeClaimClock
  offsetDay : Date
  dueDateOfOverpaidReturn : Date
  laterCreditLimit : Option Date
  deficiencyNoticeLimit : Date
  -- §19314 describes the relationship and year of the transfer.
  -- The deficiency to be offset can itself be for a different year.
  transferCounterpartYear : Nat
  deficiencyYear : Nat
  deficiencyCents : Nat
  relationship : TaxpayerPair
  affiliatesTaxedUnderChapter17 : Bool
  correctsMistakenInclusionOrDeduction : Bool
  overpaidByTransferOfIncomeOrDeduction : Bool
  sameItemsCauseExcessAndDeficiency : Bool
  overpaymentMadeFor19110 : Date
  deriving Repr, ToJson, FromJson
def sameIncomeYear (q : ChangedIncomeItem) := q.deficiencyYear == q.clock.returnAccount.taxableYear
def creditForItem (q : ChangedIncomeItem) := min q.deficiencyCents q.clock.availablePortionCents
def excessAfterItem (q : ChangedIncomeItem) := q.clock.availablePortionCents - creditForItem q
def itemCreditLimit (q : ChangedIncomeItem) : Option Date := do
  guard (q.laterCreditLimit.all Date.valid)
  let ordinary ← incomeOrdinaryEnd {q.clock with eventDate := q.offsetDay}
  return Remedy.withConsent ordinary q.laterCreditLimit
def relatedCorrectionOpen (q : ChangedIncomeItem) :=
  q.correctsMistakenInclusionOrDeduction && q.sameItemsCauseExcessAndDeficiency &&
    creditForItem q > 0 && sameIncomeYear q && q.offsetDay.valid && q.deficiencyNoticeLimit.valid &&
    q.offsetDay.stamp ≤ q.deficiencyNoticeLimit.stamp &&
    (itemCreditLimit q).any (fun d => q.offsetDay.stamp ≤ d.stamp)
def shiftSameTaxpayer (q : ChangedIncomeItem) :=
  q.relationship == .same && q.transferCounterpartYear != q.clock.returnAccount.taxableYear
def shiftRelatedTaxpayer (q : ChangedIncomeItem) :=
  q.transferCounterpartYear == q.clock.returnAccount.taxableYear &&
    (forward19110 q.relationship || reverse19110 q.relationship)
def shiftAffiliates (q : ChangedIncomeItem) :=
  q.relationship != .same && q.affiliatesTaxedUnderChapter17
def shiftLimit (q : ChangedIncomeItem) : Option Date := do
  guard q.dueDateOfOverpaidReturn.valid
  withClosures (Procedure.months q.dueDateOfOverpaidReturn 84) q.clock.qualifyingClosures
def canShiftDeduction (q : ChangedIncomeItem) :=
  q.overpaidByTransferOfIncomeOrDeduction && q.clock.availablePortionCents > 0 &&
    q.offsetDay.valid && q.clock.actualPayment.valid && q.clock.actualPayment.stamp ≤ q.offsetDay.stamp &&
    (shiftSameTaxpayer q || shiftRelatedTaxpayer q || shiftAffiliates q) &&
    (shiftLimit q).any (fun d => q.offsetDay.stamp ≤ d.stamp)
def mayRefundShiftBalance (q : ChangedIncomeItem) :=
  canShiftDeduction q && q.clock.eventDate.stamp ≤ q.offsetDay.stamp && ordinaryPreserved false q.clock
def shiftedItemRows (src : String) (q : ChangedIncomeItem) : Plan Effect :=
  let closed := !relatedCorrectionOpen q
  let first := q.overpaymentMadeFor19110
  let applied := creditForItem q
  let balance := excessAfterItem q
  let related (route : Bool) :=
     [clause (route && !closed) False (Effect.instruction "Credit this same-year deficiency. Credit or refund the balance. No further interest on the extinguished portion after the overpayment date."),
      clause (route && !closed) False (.cents applied),
      clause (route && !closed) False (.cents balance),
      clause (route && !closed && first.valid && first.stamp ≤ q.offsetDay.stamp) False (.deadline first)]
  let transferred := q.overpaidByTransferOfIncomeOrDeduction && q.clock.availablePortionCents > 0
  let allowable := canShiftDeduction q
  let untilDate := shiftLimit q
  let refund := mayRefundShiftBalance q
  let rows := if src == "19110" then
      [related (forward19110 q.relationship),related (reverse19110 q.relationship),
       directRow true "Preserve independent FTB offset and recoupment rights for barred assessments."]
    else
      [[clause allowable False (.instruction "Allow offset in computing a deficiency for the same or any other year despite other limitation periods."),
        clause allowable False (.cents applied)],
       directRow (transferred && shiftSameTaxpayer q) "Income or deduction shifted between years of the same taxpayer.",
       directRow (transferred && shiftRelatedTaxpayer q) "Income or deduction shifted within the year between §19110 relatives.",
       directRow (transferred && shiftAffiliates q) "Transfer between Part 11 Chapter 17 affiliates for the same or different years.",
       [clause (transferred && untilDate.isSome) False (.deadline (untilDate.getD q.offsetDay)),
        clause (transferred && untilDate.any (fun d => q.offsetDay.valid && q.offsetDay.stamp > d.stamp)) False
           (.instruction "Offset barred after seven years from the due date of this overpaid return.")],
       [clause allowable refund (.instruction "No refund without timely §19306 claim, agency credit or refund."),
        clause refund False (.cents (min balance (preservedPortion q.clock)))]]
  ⟨src,rows⟩
def parentCorrection : ChangedIncomeItem :=
  let clock := {extendedClaimClock with event := .proposedOverpaymentMailed true}
  ⟨clock,⟨2030,10,18⟩,⟨2026,4,15⟩,none,⟨2031,4,15⟩,2025,2025,400,.parentToChild,
    false,true,true,true,⟨2026,4,15⟩⟩
theorem proposal_preserves_less_than_claim :
    let q := parentCorrection
    relatedCorrectionOpen q ∧ ordinaryPreserved true q.clock ∧ canShiftDeduction q ∧
    !mayRefundShiftBalance q ∧ mayRefundShiftBalance {q with clock := extendedClaimClock} ∧
    canShiftDeduction {q with offsetDay := ⟨2033,4,15⟩} ∧
    !canShiftDeduction {q with offsetDay := ⟨2033,4,16⟩} ∧
    canShiftDeduction {q with deficiencyYear := 2026} ∧
    !canShiftDeduction {q with transferCounterpartYear := 2026} := by decide +kernel
theorem related_item_conserves_excess (q : ChangedIncomeItem) :
    creditForItem q + excessAfterItem q = q.clock.availablePortionCents := by
  unfold excessAfterItem creditForItem
  omega
end TaxLaw.StateProcedureLaw
