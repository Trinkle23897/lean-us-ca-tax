import TaxLaw.FranchiseRightsAdministration
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
inductive SpecializedService where
  | installments | corporationRevivor | exemption | limitedPartnershipLetter | other
  deriving Repr, ToJson, FromJson, DecidableEq
structure SpecializedFee where
  day : Date
  type : SpecializedService
  requestedAndReceived : Bool
  expedited : Bool
  allocatedDirectCostCents : Nat
  allocatedIndirectCostCents : Nat
  feeUnderApplicableRegulationCents : Option Nat
  establishedReasonableCostRelation : Bool
  deriving Repr, ToJson, FromJson
def coveredSpecializedService (p : SpecializedFee) :=
  p.day.valid && p.day.year ≥ 2005 && p.requestedAndReceived &&
    (p.type == .installments || (p.expedited && p.type != .other &&
      (p.type != .limitedPartnershipLetter || p.day.year ≥ 2010)))
def statutoryServiceFee (p : SpecializedFee) : Option Nat :=
  if !coveredSpecializedService p then none
  else if p.day.year == 2005 then
    match p.type with
    | .installments => some 2000 | .corporationRevivor => some 10000 | .exemption => some 5000
    | _ => none
  else if p.type == .limitedPartnershipLetter && p.day.year == 2010 then some 10000
  else p.feeUnderApplicableRegulationCents
def specialServiceRows (src : String) (q : SpecializedFee) : Plan Effect :=
  let eligible := coveredSpecializedService q
  let fee := statutoryServiceFee q
  let cost := q.allocatedDirectCostCents + q.allocatedIndirectCostCents
  let special := eligible && q.type != .installments
  let lp := special && q.type == .limitedPartnershipLetter
  let costBasis := eligible && q.day.year ≥ 2006 && !(lp && q.day.year == 2010)
  let row := directRow
  if src == "19590" then
    ⟨src,[row true "Legislative findings for specialized tax services.",
      row q.requestedAndReceived "Specialized services provided on request supplement standard public services.",
      row eligible "Additional costs otherwise fall on all taxpayers.",
      row eligible "Policy places the full cost on the individual or entity requesting and receiving the service.",
      row eligible "Legislature identifies a specialized service fee as the efficient and convenient means of recovering costs.",
      row eligible "Fee must reasonably relate to actual service costs." ++
        [clause eligible False (.cents cost),
         clause (eligible && !q.establishedReasonableCostRelation) False (.review "Check reasonable relationship with actual costs.")],
      row eligible "Fee revenue excluded from tax proceeds under article XIII A section 3."]⟩
  else
    ⟨src,[row eligible "Impose the specialized service fee." ++
       [clause fee.isSome False (.cents (fee.getD 0)),
        clause (eligible && fee.isNone) False (.review "Verify the regulatory fee and any separately applicable relief.")],
      row (eligible && q.type == .installments) "Installment program.",
      row special "Expedited service.",row (special && q.type == .corporationRevivor) "Corporate revivor.",
      row (special && q.type == .exemption) "Tax-exempt status.",row lp "Limited partnership revival confirmation letter.",
      row (eligible && q.day.year < 2006) "Use cost-based FTB Notice 2004-9 schedule outside the rulemaking chapter.",
      row costBasis "Set by Chapter 3.5 regulation at amounts needed to reimburse direct and indirect costs." ++
        [clause costBasis False (.cents cost)],
      row lp (if q.day.year < 2011 then "Fixed $100 letter fee." else "Letter fee determined on the regulatory cost basis.")]⟩
def serviceFeeCase : SpecializedFee := ⟨⟨2010,12,31⟩,.limitedPartnershipLetter,true,true,7500,2600,none,true⟩
theorem fee_regime_boundaries :
    statutoryServiceFee serviceFeeCase = some 10000 ∧
    statutoryServiceFee {serviceFeeCase with day := ⟨2011,1,1⟩} = none ∧
    statutoryServiceFee {serviceFeeCase with expedited := false} = none ∧
    statutoryServiceFee {serviceFeeCase with day := ⟨2005,1,1⟩,type := .installments, expedited := false} = some 2000 :=
  by decide +kernel

structure CorporateFundReceipts where
  receivedPart11AndAssociatedAmountsCents : Nat
  includedServiceFees23305eCents : Nat
  undeliveredRefundWarrantsReceivedByControllerCents : Nat
  controllerOrderedRefundOrGeneralFundTransfer : Bool
  deriving Repr, ToJson, FromJson
def corporateCredits (p : CorporateFundReceipts) :=
  p.receivedPart11AndAssociatedAmountsCents - p.includedServiceFees23305eCents +
    p.undeliveredRefundWarrantsReceivedByControllerCents
def corporateFundRows (src : String) (q : CorporateFundReceipts) : Plan Effect :=
  let ok := q.includedServiceFees23305eCents ≤ q.receivedPart11AndAssociatedAmountsCents
  ⟨src,[directRow ok "Credit Corporation Tax Fund, including undelivered refund warrants. Treat section 23305e fees separately as General Fund cost reimbursements." ++
     [clause ok False (.cents (corporateCredits q)),clause ok False (.cents q.includedServiceFees23305eCents),
      clause (!ok) False (.review "Verify included fees and total receipts.")] ++
     directRow q.controllerOrderedRefundOrGeneralFundTransfer "Draw refunds or transfer to the General Fund by Controller order.",
    directRow true "Continuously appropriated to FTB without regard to fiscal year for these payments."]⟩
theorem corporation_fund_balance (p : CorporateFundReceipts)
    (h : p.includedServiceFees23305eCents ≤ p.receivedPart11AndAssociatedAmountsCents) :
    corporateCredits p + p.includedServiceFees23305eCents =
      p.receivedPart11AndAssociatedAmountsCents + p.undeliveredRefundWarrantsReceivedByControllerCents := by
  unfold corporateCredits; omega
structure RefundFundNeed where
  requiredCurrentRentalCreditsAndRefundsCents : Nat
  unusedAnnualRentersAppropriationCents : Nat
  priorPITAdvancesAwaitingRepaymentCents : Nat
  noSubsequentAppropriation : Bool
  disabilityAmount1176_5aCents : Nat
  ftbDeterminedAdditionalPITCents : Nat
  deriving Repr, ToJson, FromJson
structure ReliefFunding where
  fromBudget : Nat
  advance : Nat
  reimbursedFromBudget : Nat
  reimbursedFromGeneralFund : Nat
  reimbursementPending : Nat
  deriving Repr, DecidableEq
def rentalFunding (q : RefundFundNeed) : ReliefFunding :=
  let avail := q.unusedAnnualRentersAppropriationCents
  let paid := min q.requiredCurrentRentalCreditsAndRefundsCents avail
  let owed := q.priorPITAdvancesAwaitingRepaymentCents
  let back := min owed (avail-paid)
  let general := if q.noSubsequentAppropriation && avail == 0 then owed else 0
  ⟨paid,q.requiredCurrentRentalCreditsAndRefundsCents-paid,back,general,owed-back-general⟩
def reliefPaymentRows (src : String) (q : RefundFundNeed) : Plan Effect :=
  let r := rentalFunding q
  let value := fun (n : Nat) (why : String) => directRow (n > 0) why ++ [clause (n > 0) False (Effect.cents n)]
  ⟨src,[directRow true "Tax Relief and Refund Account in the General Fund is continuously appropriated to FTB.",
    directRow true "Make payments otherwise required from the Personal Income Tax Fund out of this account.",
    directRow true "Controller transfers the following amounts to the account as needed.",
    value r.fromBudget "Transfer the available rental appropriation for section 17053.5 credits and refunds.",
    value r.advance "After exhaustion, the Personal Income Tax Fund advances the shortfall.",
    value r.reimbursedFromBudget "Reimburse earlier PIT Fund advances from restored appropriations." ++
      value r.reimbursedFromGeneralFund "No subsequent appropriation. Reimburse the PIT Fund from the General Fund." ++
      value r.reimbursementPending "Prior PIT Fund advances still awaiting reimbursement." ++
      [clause (r.reimbursementPending > 0 && r.fromBudget > 0) False
        (.review "Check transfer order where current rentals and reimbursements compete for appropriated funds.")],
    value q.disabilityAmount1176_5aCents "Transfer the UIC amount from the disability fund.",
    value q.ftbDeterminedAdditionalPITCents "Transfer additional necessary amounts from the Personal Income Tax Fund."]⟩
theorem advance_or_general_fund :
    let q : RefundFundNeed := ⟨11000,7000,6000,false,1500,0⟩
    rentalFunding q = ⟨7000,4000,0,0,6000⟩ ∧
    rentalFunding {q with unusedAnnualRentersAppropriationCents := 15000} = ⟨11000,0,4000,0,2000⟩ ∧
    rentalFunding {q with unusedAnnualRentersAppropriationCents := 0,noSubsequentAppropriation := true} =
      ⟨0,11000,0,6000,0⟩ := by decide +kernel
end TaxLaw.StateProcedureLaw
