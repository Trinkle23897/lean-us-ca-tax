import TaxLaw.ExciseBuyerClocks
import TaxLaw.FranchiseRightsAdministration
import TaxLaw.PlaintiffIdentity
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

def reportedBuyerFacts (x : Merchants.Succession) :=
  x.releaseOn.valid && x.bought.valid && x.bought.stamp ≤ x.releaseOn.stamp &&
    [x.requestReceived,x.recordsAvailable,x.purchaseReported,x.clearanceIssuedOrBoardPaidReceiptProduced,
     x.agencyMailedRequiredSumToRecordAddress].all (fun p => p.all (fun d => d.valid && d.stamp ≤ x.releaseOn.stamp))
def successorClockRows (src : String) (diesel : Bool) (x : Merchants.Succession) : Plan Effect :=
  let valid := reportedBuyerFacts x
  let active := x.contractBusinessOrStockForValue && valid
  let risk := if diesel then dieselBuyerRisk x else Merchants.buyerRisk x
  let day := risk.answerThrough
  let noNotice := day.any fun last => last.stamp < x.releaseOn.stamp &&
    !x.agencyMailedRequiredSumToRecordAddress.any (fun d => d.stamp ≤ last.stamp)
  let date (p : Option Date) : List (Norm Effect) :=
    [clause (active && p.isSome) False (.deadline (p.getD x.bought))]
  let first := [
    [clause (!valid) False (.review "Supply dated events through the release of funds and check earlier defaults separately."),
     clause active False (.instruction "Personal exposure for failure to withhold is capped at the money value of the price."),
     clause active False (.cents risk.personalExposureOnThisFailureCents)],
    directRow active "Issue the certificate or mail the amount required to the buyer's record address within 60 days of the latest listed event." ++ date day,
    directRow (active && day.isNone) "All listed events must occur to start the certificate clock.",
    date x.requestReceived]
  let last := [date x.recordsAvailable,
    [clause (active && noNotice) False (.instruction "Failure to mail timely notice releases any further duty to withhold."),
     clause active False (.cents risk.furtherWithholdingCents),
     clause (active && risk.enforceThrough.isSome) False (.instruction "Enforce successor obligations no later than three years after notice of the purchase."),
     clause (active && risk.enforceThrough.any (fun d => d.stamp < x.releaseOn.stamp)) False
        (.instruction "The ordinary last enforcement date has passed.")] ++ date risk.enforceThrough]
  ⟨src,first ++ (if diesel then [] else [date (some x.bought)]) ++ last⟩

inductive RecoveryCharge where
  | tax | fee | interest | penalty | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure RecoveryParty where
  adjudicated : Date
  charge : RecoveryCharge
  againstBoardOrSuccessor : Bool
  toRecoverAmountPaid : Bool
  under50145 : Bool
  byPayer : Bool
  payerIsInsurer : Bool
  byOrInNameOfAssignee : Bool
  acquiredBusinessGivingRiseToCharge : Bool
  therebySucceededToPayerInterest : Bool
  deriving Repr, ToJson, FromJson
def successorNotAssignee (src : String) (x : RecoveryParty) :=
  src != "13108" && x.acquiredBusinessGivingRiseToCharge && x.therebySucceededToPayerInterest
def partyBarAppliesHere (src : String) (x : RecoveryParty) :=
  x.toRecoverAmountPaid &&
    if src == "13108" then
      x.adjudicated.valid && x.adjudicated.stamp ≥ 20130701 &&
        [RecoveryCharge.tax,.penalty,.interest].contains x.charge
    else x.againstBoardOrSuccessor && (src != "50149" || x.under50145) &&
      x.charge == (if src == "43478" then RecoveryCharge.tax else .fee)
def judgmentForPartyBlocked (src : String) (x : RecoveryParty) :=
  let assignee := x.byOrInNameOfAssignee && !successorNotAssignee src x
  let nonpayer := !x.byPayer || (src == "13108" && !x.payerIsInsurer)
  let p : LiteralLaw.Plaintiff :=
    ⟨partyBarAppliesHere src x,x.charge == .tax,.board,assignee,false,false,true,nonpayer⟩
  LiteralLaw.judgmentBar ⟨.board,false,.amount⟩ p == .barred
def plaintiffBarRows (src : String) (x : RecoveryParty) : Plan Effect :=
  let barred := judgmentForPartyBlocked src x
  ⟨src,[
    [clause barred False (.instruction "The court may not enter judgment in this plaintiff's favor."),
     clause (partyBarAppliesHere src x && !barred) False (.instruction "The plaintiff satisfies this section's identity restriction.")],
    [clause (src == "13108" && !x.adjudicated.valid) False (.review "Verify the July 1, 2013 operative date."),
     clause (src == "13108" && partyBarAppliesHere src x) False (.instruction "The insurer payment rule is operative."),
     clause (partyBarAppliesHere src x && successorNotAssignee src x) False
       (.instruction "A successor acquiring the relevant business is excluded from assignee. Establish payment independently.")]]⟩
def successorWithPayment (src : String) : RecoveryParty :=
  ⟨⟨2025,5,1⟩,if src == "43478" || src == "13108" then .tax else .fee,true,true,true,
    true,src == "13108",true,true,true⟩
theorem successor_exception_preserves_payer_test :
    !judgmentForPartyBlocked "46528" (successorWithPayment "46528") ∧
    judgmentForPartyBlocked "46528" {successorWithPayment "46528" with byPayer := false} ∧
    judgmentForPartyBlocked "13108" (successorWithPayment "13108") ∧
    !judgmentForPartyBlocked "13108" {successorWithPayment "13108" with adjudicated := ⟨2013,6,30⟩} :=
  by decide +kernel
end TaxLaw.StateProcedureLaw
