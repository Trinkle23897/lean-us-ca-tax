import TaxLaw.AdministrativeRefundAppeals
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)
open California.Statute (plusDays)

def disallowanceReasonsFrom := plusDays 181 ⟨1999,10,10⟩
def requiresDisallowanceReasons (d : Date) := d.valid && disallowanceReasonsFrom.stamp ≤ d.stamp
def administrativeAppealRows (src : String) (interest : Bool) (q : RefundDocket) : Plan Effect :=
  let now := q.steps.brought
  let valid := observedDocket interest q
  let sent := valid && (refundNotice q).isSome
  let denied := valid && q.denial.isSome
  let appealed := validRefundAppeal interest q
  let appealEnd := appealLastDay q
  let decision := decisionOn interest q
  let final := isFinalRefundAction interest q
  let last := finalAppealDay interest q
  let petitionEnd := rehearingThrough interest q
  let correction := compelledRevision q
  let wait := waitingEnds interest q
  let window := [
    clause (sent && (!interest || denied)) False (Effect.instruction "Appeal the FTB action in writing to the tax appeals board within 90 days of mailing."),
    clause (sent && (!interest || denied) && appealEnd.isSome) False (.deadline (appealEnd.getD now)),
    clause (sent && (!interest || denied) && final) appealed (.instruction "The FTB action is final at expiration absent timely appeal. Apply any statutory correction."),
    clause appealed False (.instruction "Valid appeal of the claim on these dates."),
    clause (!valid) False (.review "Confirm perfection of the claim, dates, closures and order of events.")]
  let rows : List (List (Norm Effect)) :=
    if src == "19321" then
      [[clause (valid && final) False (.instruction "Only the allowed portion remains a claim for purposes of §19306."),
        clause (valid && final) False (.cents (claimRemaining19306 q))]]
    else if src == "19323" then
      [[clause denied False (.instruction "Notify the taxpayer of the refund disallowance."),
        clause (denied && q.denial.any requiresDisallowanceReasons) False (.instruction "Explain the disallowance.")],
       [clause True False (.deadline disallowanceReasonsFrom),
        clause (denied && q.denial.any requiresDisallowanceReasons) False
          (.instruction "Amendment applies after the 180th day following the 1999 act's effective date.")]]
    else if src == "19324" then
       [window,
        [clause correction.isSome False (.instruction "The FTB must credit excess against taxes due under this part. Refund the balance."),
         clause correction.isSome False (.cents (correction.getD (0,0)).1),
         clause correction.isSome False (.cents (correction.getD (0,0)).2),
         clause (denied && q.corrected.isSome && correction.isNone && inAppeal false q) False
           (.review "Recheck evidence upon finality of the appeal under §19384.")]]
    else if src == "19331" then
       [[clause valid False (.deadline wait),
         clause (valid && !sent && wait.stamp < now.stamp) False
           (.instruction "Before notice is mailed the taxpayer may treat the refund claim as disallowed and appeal."),
         clause (valid && q.steps.bankruptcySubstitution505) False (.days 120)]]
    else if src == "19342" then [directRow denied "Notify the taxpayer of the disallowance of interest."]
    else if src == "19343" then [window]
    else if src == "19333" || src == "19345" then
      [[clause appealed False (.instruction "Hear and decide the appeal."),
        clause decision.isSome False (.instruction "Notify taxpayer and FTB forthwith of the determination and reasons.")]]
    else
      [[clause petitionEnd.isSome False (.instruction "Taxpayer or FTB may petition the board for rehearing through the 30-day period."),
        clause petitionEnd.isSome False (.deadline (petitionEnd.getD now)),
        clause (properPetition interest q) False (.instruction "Finality waits until expiration of 30 days from issuance of the rehearing opinion."),
        clause last.isSome False (.deadline (last.getD now)),
        clause (appealed && final) False (.instruction "Determination final.")]]
  ⟨src, rows⟩

structure PaperRefundAppeal where
  mailedToBoardAtSacramento : Bool
  appealCopies : Nat
  copiesOfEachSupportingItem : List Nat
  receivedByBoard : Bool
  forwardedToFtbAtSacramento : Bool
  appealForwarded : Nat
  forwardedSupportingItems : List Nat
  submittedOn : Date
  deriving Repr, ToJson, FromJson
def receivedSets (q : PaperRefundAppeal) :=
  q.mailedToBoardAtSacramento && 2 ≤ q.appealCopies && q.copiesOfEachSupportingItem.all (· ≥ 2)
def forwardedSet (q : PaperRefundAppeal) :=
  q.receivedByBoard && q.forwardedToFtbAtSacramento && q.appealForwarded ≥ 1 &&
    q.forwardedSupportingItems.length == q.copiesOfEachSupportingItem.length &&
    q.forwardedSupportingItems.all (· ≥ 1)
def paperRefundAppealRows (src : String) (q : PaperRefundAppeal) : Plan Effect :=
  ⟨src,[[clause True False (.instruction "Printed mailing rule calls for two copies of the appeal and each supporting document to the State Board of Equalization in Sacramento."),
    clause (receivedSets q) False (.instruction "Appeal meets the printed mailing and copy counts."),
    clause q.receivedByBoard False (.instruction "Upon receipt forward one of each to the Franchise Tax Board in Sacramento."),
    clause (forwardedSet q) False (.instruction "The second agency received the required set."),
    clause (q.submittedOn.stamp ≥ 20180101) False (.review "Apply the transfer of appeal jurisdiction to OTA and its governing filing rules.")]]⟩
def paperRefundExample : PaperRefundAppeal := ⟨true,2,[2,3],true,true,1,[1,1],⟨2017,2,23⟩⟩

structure PaidProtest where
  article3Chapter4 : Bool
  appealedToBoard : Bool
  submittedOn : Date
  paidOn : Date
  paidWithOrAfterSameDayFiling : Bool
  taxInDisputeCents : Nat
  appliedBeforeDecisionCents : Nat
  agencyActedOn : Option Date
  paymentPrecededSameDayDecision : Bool
  deriving Repr, ToJson, FromJson
def turnsIntoClaim (q : PaidProtest) :=
  q.article3Chapter4 && q.taxInDisputeCents > 0 && q.taxInDisputeCents ≤ q.appliedBeforeDecisionCents &&
    q.submittedOn.valid && q.paidOn.valid && (q.submittedOn.stamp < q.paidOn.stamp ||
      (q.submittedOn == q.paidOn && q.paidWithOrAfterSameDayFiling)) &&
    q.agencyActedOn.all (fun d => d.valid && (q.paidOn.stamp < d.stamp ||
       (q.paidOn == d && q.paymentPrecededSameDayDecision)))
def conversionRows (src : String) (q : PaidProtest) : Plan Effect :=
  ⟨src,[directRow (turnsIntoClaim q)
      (if q.appealedToBoard then "The appeals board must treat this as an appeal of a refund denial."
       else "FTB must treat this protest as a claim for refund.") ]⟩
def paidOnDecisionDay : PaidProtest :=
  ⟨true,false,⟨2025,1,15⟩,⟨2025,4,18⟩,false,93000,93000,some ⟨2025,4,18⟩,true⟩
theorem appeal_copy_counts_and_conversion :
    !receivedSets {paperRefundExample with copiesOfEachSupportingItem := [2,1]} ∧
    !forwardedSet {paperRefundExample with forwardedSupportingItems := [1]} ∧
    turnsIntoClaim paidOnDecisionDay ∧
    !turnsIntoClaim {paidOnDecisionDay with paymentPrecededSameDayDecision := false} ∧
    !requiresDisallowanceReasons ⟨2000,4,7⟩ ∧ requiresDisallowanceReasons ⟨2000,4,8⟩ :=
    by decide +kernel
end TaxLaw.StateProcedureLaw
