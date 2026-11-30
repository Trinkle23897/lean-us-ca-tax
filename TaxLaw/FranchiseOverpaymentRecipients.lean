import TaxLaw.DeficiencyOffsets
import TaxLaw.FranchiseIncompleteClaims
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)

inductive FranchiseAccount where
  | individual | joint18521 | trust | estate | corporation | other
  deriving Repr, DecidableEq, ToJson, FromJson
inductive TaxRefundEvent where
  | ftbFindsOverpayment | appealsBoardFindsOverpayment | ftbFindsNotRequired
  | judgmentAgainstFTB | illegallyLevied | other
  deriving Repr, DecidableEq, ToJson, FromJson
inductive RecipientStatus where
  | unchanged | reorganization | merger | consolidation | dissolution | trust | estate
  | administrator | executor | successor
  deriving Repr, DecidableEq, ToJson, FromJson
structure FranchiseExcess where
  event : TaxRefundEvent
  account : FranchiseAccount
  status : RecipientStatus
  part : String
  amountCents : Nat
  thenDueFromTaxpayer : Nat
  thenDueFromBoth : Nat
  dueAndPayableUnderThisPart : Nat
  taxesDue : Nat
  interestDue : Nat
  proposedCredit : Nat
  deriving Repr, ToJson, FromJson
def incomeLiabilityPart (part : String) := ["10","10.2","11"].contains part
def refundDistribution (q : FranchiseExcess) : OffsetResult :=
  if q.event == .judgmentAgainstFTB then postedOffset (q.taxesDue+q.interestDue) q.amountCents q.amountCents
  else postedOffset (if q.event == .ftbFindsNotRequired then q.dueAndPayableUnderThisPart
      else if q.account == .joint18521 then q.thenDueFromBoth else q.thenDueFromTaxpayer)
      q.amountCents q.proposedCredit
def corporateDestination (s : RecipientStatus) : String :=
  match s with
  | .consolidation | .reorganization | .merger => "Refund to the corporate successor."
  | .dissolution => "Refund to shareholders upon dissolution."
  | _ => "Refund to the corporation."
def judgmentDestination (q : FranchiseExcess) : String :=
  if q.account == .corporation then corporateDestination q.status
  else if q.status == .trust then "Refund to the taxpayer's trust."
  else if q.status == .estate then "Refund to the taxpayer's estate."
  else "Refund to the taxpayer."
def voluntaryRecipient (s : RecipientStatus) : String :=
  match s with
  | .successor | .consolidation | .reorganization | .merger => "May refund to the taxpayer's successor."
  | .administrator => "May refund to the taxpayer's administrator."
  | .executor => "May refund to the taxpayer's executor."
  | _ => "May refund to the payer."
def distributionAmounts (active : Bool) (r : OffsetResult) :=
  [clause active False (Effect.cents r.limitCents),
   clause active False (.cents r.appliedCents),
   clause active False (.cents (r.availableCents - r.appliedCents))]
def franchiseDistributionRows (src : String) (q : FranchiseExcess) : Plan Effect :=
  let amount := refundDistribution q
  let covered := incomeLiabilityPart q.part && q.amountCents > 0
  let found := covered && (q.event == .ftbFindsOverpayment || q.event == .appealsBoardFindsOverpayment)
  let notRequired := covered && q.event == .ftbFindsNotRequired
  let judgment := q.event == .judgmentAgainstFTB
  let rows := if src == "19301" then
     [directRow found "For any year and reason the agency may credit any amount then due. Refund the balance. Amounts are the credit ceiling, actual credit and balance." ++ distributionAmounts found amount,
      directRow (found && q.account == .joint18521) "Joint return. Credit amounts due from both. Refund to both names as paid.",
      directRow (found && q.account == .corporation) (corporateDestination q.status)]
    else if src == "19302" then
     [directRow notRequired "Record the payment that was not required. May credit the payer's debts then due and payable under this part or refund the full sum or balance." ++
       distributionAmounts notRequired amount ++ directRow notRequired (voluntaryRecipient q.status)]
    else if src == "19392" then
     [directRow judgment "Credit judgment amount first against taxes and interest due. Treasurer refunds the balance on Controller warrants." ++
       distributionAmounts judgment amount ++ directRow judgment (judgmentDestination q)]
    else [directRow (q.event == .illegallyLevied) "Record the reasons for the illegal levy, then authorize cancellation of the tax."]
  ⟨src,rows⟩
def jointRefundCase (finding : TaxRefundEvent) : FranchiseExcess :=
  ⟨finding,.joint18521,.unchanged,"10",51000,47000,35000,42000,26000,8400,12000⟩
theorem judgment_credit_before_refund (q : FranchiseExcess) (h : q.event = .judgmentAgainstFTB) :
    (refundDistribution q).appliedCents = min (q.taxesDue+q.interestDue) q.amountCents := by
  simp [refundDistribution,postedOffset,h]
theorem both_debtors_and_mandatory_credit :
   (refundDistribution {(jointRefundCase .ftbFindsOverpayment) with proposedCredit := 45000}).appliedCents = 35000 ∧
   (refundDistribution (jointRefundCase .ftbFindsNotRequired)).appliedCents = 12000 ∧
   (refundDistribution (jointRefundCase .judgmentAgainstFTB)).appliedCents = 34400 :=
   by decide +kernel

structure DescriptionToFTB where
  specifiedByFTB : Date
  delivered : Option Date
  lines : Nat
  deriving Repr, ToJson, FromJson
structure DepositInstructions where
  article18501Return : Bool
  individual : Bool
  accountsAllowed : Nat
  scholarshare : DescriptionToFTB
  able : DescriptionToFTB
  deriving Repr, ToJson, FromJson
def timelyDescription (q : DescriptionToFTB) :=
  q.specifiedByFTB.valid && q.delivered.any (fun d => d.valid && d.stamp ≤ q.specifiedByFTB.stamp) &&
    0 < q.lines && q.lines ≤ 5
def scholarshipRows (src : String) (q : DepositInstructions) : Plan Effect :=
  let active := q.article18501Return
  let describe (board : String) (x : DescriptionToFTB) :=
    [clause active False (Effect.instruction (board ++ " must supply FTB a description of at most five lines by the date set by FTB.")),
     clause (active && x.specifiedByFTB.valid) False (.deadline x.specifiedByFTB),
     clause (active && timelyDescription x) False (.instruction "Description supplied within date and length limits.")]
  let rows := if src == "19303" then
      [[clause (active && q.individual) False (Effect.instruction "Revise returns to let individuals designate multiple direct deposit accounts at financial institutions."),
        clause (active && q.individual && q.accountsAllowed < 2) False (.instruction "Add capacity for multiple accounts.")]]
    else
      [directRow active "Explain direct deposit of part of the refund into Golden State Scholarshare College Savings Trust or California ABLE Program Trust.",
       describe "Scholarshare Investment Board" q.scholarshare,
       describe "California ABLE Act Board" q.able,
       directRow active "Revise instructions in the most cost-effective manner.",
       directRow active "Scholarshare Trust has the meaning in Education Code §69980(e).",
       directRow active "ABLE Program Trust has the meaning in Welfare and Institutions Code §4875."]
  ⟨src,rows⟩
def depositsToTrusts : DepositInstructions :=
  let timely : DescriptionToFTB := ⟨⟨2026,7,9⟩,some ⟨2026,7,9⟩,5⟩
  ⟨true,true,1,timely,{timely with lines := 6}⟩
theorem both_description_conditions :
    timelyDescription depositsToTrusts.scholarshare ∧ !timelyDescription depositsToTrusts.able ∧
    !timelyDescription {depositsToTrusts.scholarshare with delivered := some ⟨2026,7,10⟩} :=
     by decide +kernel
end TaxLaw.StateProcedureLaw
