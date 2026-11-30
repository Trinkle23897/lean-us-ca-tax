import TaxLaw.ExciseRecoveryOptions
import TaxLaw.ExciseActionParagraphs
import TaxLaw.RetailBusinessLiability

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
structure RetailRecoupment where
  madeOrAllowed : Nat
  correctlyDue : Nat
  certifiedToControllerOrSpecialRefundApproved : Option Date
  article : Nat
  proposedOn : Date
  fraud : Bool
  deriving Repr, ToJson, FromJson
def erroneousRetail (p : RetailRecoupment) := p.madeOrAllowed - p.correctlyDue
def retailRecoveryLast (p : RetailRecoupment) :=
  (p.certifiedToControllerOrSpecialRefundApproved.filter Date.valid).map (fun t => Procedure.months (Merchants.quarterDue t) 36)
def retailDeficiencyAllowed (p : RetailRecoupment) :=
  erroneousRetail p > 0 && [2,4].contains p.article && p.proposedOn.valid &&
    p.certifiedToControllerOrSpecialRefundApproved.all (fun d => d.valid && d.stamp ≤ p.proposedOn.stamp) &&
    (p.fraud || (retailRecoveryLast p).any (fun d => p.proposedOn.stamp ≤ d.stamp))
def retailRecoupmentStep (p : RetailRecoupment) :=
  let due := erroneousRetail p
  let last := retailRecoveryLast p
  regionalRow (due>0) "Board may recover erroneous portion." ++ regionalAmount (due>0) due ++
    regionalRow (retailDeficiencyAllowed p) "May issue Article 2 or 4 deficiency determination." ++
    dueOn (due>0 && !p.fraud && last.isSome) (last.getD p.proposedOn) ++
    seek (due>0 && (!p.proposedOn.valid || (!p.fraud && last.isNone))) "Verify applicable starting event and determination date."
def certifiedRecoveryRows (src : String) (p : RetailRecoupment) : Plan RegionalEffect :=
  ⟨src,[regionalRow (erroneousRetail p > 0)
      "Controller may recover erroneous refund or credit in competent Sacramento County court in the name of the People.",
    regionalRow (erroneousRetail p > 0) "Alternative remedy. Measure from board certification of overpayment to Controller." ++
      retailRecoupmentStep p]⟩
structure PropertyCreditPurchase where
  paidReimbursementOrUse : Nat
  otherwiseExempt : Bool
  paymentProofIncludesDate : Bool
  describesProperty : Bool
  statesPrice : Bool
  statesTax : Bool
  selfReportedUse : Bool
  suppliesUseAmountAndPeriod : Bool
  deriving Repr, ToJson, FromJson
structure PropertyCreditClaim where
  purchasesForCredit : List PropertyCreditPurchase
  authorized17053_49or23649BeforeCarry : Nat
  carryUsableNow : Nat
  taxAfterOtherCredits : Nat
  earliestForClaimedCredit : Date
  filed : Date
  prescribedForm : Bool
  returnCopy : Bool
  irrevocableWaiverEquivalentCredit : Bool
  claimed : Nat
  refundRecovery : RetailRecoupment
  deriving Repr, ToJson, FromJson
def propertyPaymentProved (x : PropertyCreditPurchase) :=
  x.paidReimbursementOrUse > 0 &&
    (x.otherwiseExempt || (x.paymentProofIncludesDate && x.describesProperty && x.statesPrice && x.statesTax)) &&
    (!x.selfReportedUse || x.suppliesUseAmountAndPeriod)
def propertyRefundLimit (p : PropertyCreditClaim) :=
  min p.taxAfterOtherCredits (p.authorized17053_49or23649BeforeCarry+p.carryUsableNow)
def propertyRefundReady (p : PropertyCreditClaim) :=
  p.filed.valid && p.earliestForClaimedCredit.valid && p.filed.stamp ≥ p.earliestForClaimedCredit.stamp &&
    !p.purchasesForCredit.isEmpty && p.purchasesForCredit.all propertyPaymentProved &&
    p.irrevocableWaiverEquivalentCredit && p.prescribedForm && p.returnCopy && p.claimed ≤ propertyRefundLimit p
def propertyCreditRows (src : String) (p : PropertyCreditClaim) : Plan RegionalEffect :=
  let ready := propertyRefundReady p
  let issued := p.refundRecovery.madeOrAllowed
  let need := fun (field : PropertyCreditPurchase → Bool) (name : String) =>
    regionalRow (p.purchasesForCredit.any (fun t => !t.otherwiseExempt && !field t)) name
  ⟨src,[regionalRow true "In-lieu ceiling based on credit usable now and tax after other credits." ++
      regionalAmount true (propertyRefundLimit p) ++ startsOn p.earliestForClaimedCredit.valid p.earliestForClaimedCredit ++
      regionalRow ready "Claim meets listed payment, filing, waiver and amount tests." ++ regionalAmount ready p.claimed ++
      seek (!ready) "Check each purchase, date, prescribed filing and available credit.",
    need (·.paymentProofIncludesDate) "Document purchase date.",need (·.describesProperty) "Describe property.",
    need (·.statesPrice) "Document price.",need (·.statesTax) "Document tax paid.",
    regionalRow (p.purchasesForCredit.any (fun t => t.selfReportedUse && !t.suppliesUseAmountAndPeriod))
      "Include self-reported use tax and remittance period.",
    regionalRow (p.claimed>0) "Attach income or corporate tax return. Irrevocably waive equivalent credit.",
    regionalRow (issued>0) "No refund interest.",
    regionalRow (erroneousRetail p.refundRecovery>0) "Use refund approval as starting event, overriding §6961." ++
      retailRecoupmentStep p.refundRecovery,
    regionalRow (p.claimed>0) "Report claimant and amount issued to FTB annually in agreed form and manner." ++
      regionalAmount (p.claimed>0) issued,
    regionalRow (issued>0) "Approved refund payable from General Fund."]⟩
structure VendorRefund where
  chapter3Payment : Nat
  pursuantTo6481Or6511Determination : Nat
  claimedOn6401Ground : Bool
  boardSatisfiedVendorPaidSalesTaxToState : Bool
  deriving Repr, ToJson, FromJson
def vendorRefundRows (src : String) (p : VendorRefund) : Plan RegionalEffect :=
  let regular := p.chapter3Payment-p.pursuantTo6481Or6511Determination
  let barred := regular>0 && p.claimedOn6401Ground && !p.boardSatisfiedVendorPaidSalesTaxToState
  ⟨src,[regionalRow barred "Credit or refund barred on this ground." ++ regionalAmount barred regular,
    regionalRow (p.pursuantTo6481Or6511Determination>0) "Determination payments excluded from this bar." ++
      seek (p.chapter3Payment<p.pursuantTo6481Or6511Determination) "Reconcile aggregate payments and determination component."]⟩
structure SmogAccount where
  onDay : Date
  registrationFeePaid : Nat
  penaltiesOnFee : Nat
  interestVehicle1673_2or4 : Nat
  jordanCostsFixedByBindingArbitration : Nat
  returnedForWrongAddress : Bool
  addressAscertained : Option Date
  transferredBack : Option Date
  accountBalance : Nat
  encumbered : Nat
  deriving Repr, ToJson, FromJson
def smogAccountRows (src : String) (x : SmogAccount) : Plan RegionalEffect :=
  let eligible := x.registrationFeePaid > 0
  let undelivered := eligible && x.returnedForWrongAddress
  let valid := x.onDay.valid && x.addressAscertained.all Date.valid && x.transferredBack.all Date.valid &&
    x.encumbered ≤ x.accountBalance
  let found := paidByDate x.onDay x.addressAscertained
  let ended := paidByDate x.onDay x.transferredBack
  let earlier := (x.addressAscertained.getD x.onDay).stamp < (x.transferredBack.getD x.onDay).stamp
  let resend := found && (!ended || earlier)
  let revert := valid && x.onDay.stamp ≥ 20040630
  ⟨src,[regionalRow true "Transfer from General Fund to new Smog Impact Fee Refund Account in Special Deposit Fund." ++
      regionalAmount true 66526100000,
    regionalRow true "Continuously appropriated to DMV. Pay fee refund with penalties and interest, and arbitrated Jordan settlement costs." ++
      regionalAmount eligible (x.registrationFeePaid+x.penaltiesOnFee+x.interestVehicle1673_2or4) ++
      regionalAmount true x.jordanCostsFixedByBindingArbitration,
    regionalRow (valid && undelivered && !found && !ended) "Retain returned refund in account." ++ seek (!valid) "Check dates and account balance.",
    regionalRow (valid && undelivered && resend) "Mail refund to corrected address.",
    regionalRow (valid && undelivered && ended && !resend) "Return transfer terminates retention." ++
      seek (undelivered && found && ended && x.addressAscertained == x.transferredBack) "Check ordering on this date.",
    regionalRow revert "Unencumbered balance reverts to General Fund." ++ regionalAmount revert (x.accountBalance-x.encumbered),
    regionalRow true "Tax refund appropriation excluded from state appropriations subject to limitation."]⟩
def certifiedRefund : RetailRecoupment := ⟨100000,95000,some ⟨2022,3,10⟩,2,⟨2025,4,30⟩,false⟩
def propertyInLieu : PropertyCreditClaim :=
  ⟨[⟨5500,false,true,true,true,true,true,true⟩],4500,400,2000,⟨2005,4,1⟩,⟨2005,4,2⟩,
   true,true,true,2000,⟨2000,2000,some ⟨2005,5,1⟩,2,⟨2006,1,1⟩,false⟩⟩
theorem controller_certificate_and_tax_limit :
    retailDeficiencyAllowed certifiedRefund = true ∧
    retailDeficiencyAllowed {certifiedRefund with proposedOn := ⟨2025,5,1⟩} = false ∧
    propertyRefundReady propertyInLieu = true ∧ propertyRefundReady {propertyInLieu with claimed := 2001} = false ∧
    graceApplicable "6961" {(erroneousRefund "6961") with actionDate := ⟨1999,7,1⟩} = true := by decide +kernel
theorem sales_compliance_within_forty_five :
    penaltyWaived "6565" true .removesTermination signedAfterBill = true ∧
    penaltyWaived "6565" true .removesTermination {signedAfterBill with signedOverAgreedTerm := some ⟨2025,2,16⟩} = false :=
  by decide +kernel
theorem timely_sales_suit_preserves_claim (x : LiteralLaw.CourtSteps) (v : LiteralLaw.NoticeResult)
    (h : LiteralLaw.afterMail (.waiver 6901) x = some v) (t : v.maySueOnTheseTerms) :
    claimAt (decidePlan (refundNoticeRows "6933" (.waiver 6901) x)) 1 0 = some .unmet := by
  have n := LiteralLaw.no_waiver_in_time _ _ _ h t
  simp [claimAt,decidePlan,refundNoticeRows,LiteralLaw.NoticeLaw.waives,judge,clause,h,n]
end TaxLaw.StateProcedureLaw
