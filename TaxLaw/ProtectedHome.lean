import TaxLaw.BeforeLevy
namespace TaxLaw.TraderRights
open Lean SourceReading Procedure Merchants
structure HistoricalInvestor where
  liabilityFromOwnershipSubjectPart10YearEnding : Date
  section6112AndIRS6700or6701OrFTB19177or19178Penalty : Bool
  individualSpouseOrFormerSpouse : Bool
  freeOfManagementPromotionCreationOperationControl : Bool
  reasonableMoreLikelyThanNotBeliefThen : Bool
  ownsPrincipalResidenceIncludingDeclaredHomestead : Bool
  substantiatedNotification : Date
  written : Bool
  proceedsFromSaleCollected : Option Date
  amountWith19521Interest : Nat
  otherObligationsExcludingCoveredUnderpayment : Nat
  denialNotified : Option Date
def innocentHolder (q : HistoricalInvestor) :=
  q.liabilityFromOwnershipSubjectPart10YearEnding.stamp ≤ 20001231 &&
  q.section6112AndIRS6700or6701OrFTB19177or19178Penalty &&
  q.individualSpouseOrFormerSpouse && q.freeOfManagementPromotionCreationOperationControl &&
  q.reasonableMoreLikelyThanNotBeliefThen && q.ownsPrincipalResidenceIncludingDeclaredHomestead
structure HomeRefund where
  offset : Nat
  back : Nat
  deemedDenialAvailableAfterUnlessMailed : Date
  suitThrough : Date
def refundProceeds (x : HistoricalInvestor) : Option HomeRefund := do
  let d ← x.proceedsFromSaleCollected
  let last := months d 12
  if !innocentHolder x || d.stamp ≤ 20020101 || !x.written ||
    x.substantiatedNotification.stamp < d.stamp || x.substantiatedNotification.stamp ≥ last.stamp then none
  else
    let m := x.amountWith19521Interest
    let elsewhere := x.otherObligationsExcludingCoveredUnderpayment
    return ⟨min m elsewhere,m-elsewhere,months x.substantiatedNotification 6,
      later last (x.denialNotified.map (California.Statute.plusDays 90))⟩
def homeRelease : Article "CA:21015.6" :=
  ⟨direct innocentHolder (fun x =>
    ("On substantiation and notification, protect home and proceeds against covered levy, release covered lien without satisfaction.",
     refundProceeds x))⟩
theorem only_historic_debts (q : HistoricalInvestor) (recent : q.liabilityFromOwnershipSubjectPart10YearEnding.stamp > 20001231) :
    innocentHolder q = false ∧ refundProceeds q = none := by
  have h : innocentHolder q = false := by simp [innocentHolder,Nat.not_le_of_gt recent]
  refine ⟨h,?_⟩
  unfold refundProceeds; cases q.proceedsFromSaleCollected <;> simp [h]
end TaxLaw.TraderRights
