import TaxLaw.RedeemingInInstallments
import TaxLaw.ProvenRemittance

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
open Secured (Moment)

structure TaxInstrument where
  method : BillPayment.Tender
  acceptedOn : Date
  collectorAccepts : Bool
  clearance : BillPayment.Clearance
  requestedDocuments : Bool
  designatedAccount : Bool
  requiredLaterTransfers : Bool
  securedTwoLatest : Nat × Nat
  unsecuredLatest : Nat
  failureChargeAuthorized : Nat
  processingNoticeCancellationCosts : Nat
  failureNoticed : Bool
  countyOrCollectingCharterCity : Bool
  certificateExpires : Date
  payableInstallment : Nat
  delinquencyDay : Date
  certificateForEligibleCharges : Nat
  accompanying : Nat
  additionalLateCharges : Nat
  deriving Repr, ToJson, FromJson
def certificateTender (p : TaxInstrument) :=
  let remainder := p.payableInstallment-p.certificateForEligibleCharges
  let enough := p.certificateForEligibleCharges>0 && p.certificateForEligibleCharges≤p.payableInstallment && p.accompanying≥remainder
  let timely := Supp.fiscal p.delinquencyDay<1978 || p.acceptedOn.stamp≤p.delinquencyDay.stamp
  p.method==.certificate && p.delinquencyDay.valid && BillPayment.certificateValid p.countyOrCollectingCharterCity enough
    timely (p.accompanying≥remainder+p.additionalLateCharges) p.acceptedOn p.certificateExpires
def instrumentRows (src : String) (p : TaxInstrument) : Plan RegionalEffect :=
  let paper := BillPayment.paper p.method
  let wire := p.method==.wire
  let ordered := BillPayment.eftRequired p.requiredLaterTransfers (p.securedTwoLatest.1+p.securedTwoLatest.2) p.unsecuredLatest
  let result := BillPayment.reversed p.clearance p.acceptedOn p.failureChargeAuthorized p.processingNoticeCancellationCosts
  let paid := p.collectorAccepts && result.effectiveOn.any Date.valid
  let failed := result.cancelEntryLienRemains
  let cert := p.method==.certificate
  let late := cert && Supp.fiscal p.delinquencyDay≥1978 && p.acceptedOn.stamp>p.delinquencyDay.stamp
  let rows := match src with
    | "2503.2" => [regionalRow true "Collector may accept EFT for purchase, tax, assessment or redemption.",
      regionalRow ordered "Taxpayer or paying agent must make subsequent payments by EFT.",
      parcelTest (wire && p.requestedDocuments && p.designatedAccount),
      regionalRow (wire && !failed) "Costs are collection administration.",
      startsOn (wire && paid && p.designatedAccount) p.acceptedOn ++ regionalRow (wire && result.needsConfirmation) "Await bank acceptance of ordered payment.",
      regionalRow (wire && failed) "Cancel entry in original record. Lien stands. Immediately notify payer in writing.",
      regionalRow (wire && failed && p.failureNoticed) "May add authorized cost-limited fee to bill under §2621." ++
        regionalAmount (wire && failed && p.failureNoticed) result.additionalCents]
    | "2505" => [regionalRow paper "Collector or treasurer may accept negotiable paper.",
      regionalRow (certificateTender p) "Accept eligibility certificate." ++ regionalAmount cert (p.payableInstallment-p.certificateForEligibleCharges),
      regionalAmount late p.additionalLateCharges,dueOn cert p.certificateExpires]
    | "2509" => [regionalRow (paper && failed) "Dishonored on due presentment. Cancel official entries and preserve lien.",
      regionalRow paper "Accepting officer keeps memoranda needed for cancellation."]
    | _ => [regionalRow (paper && failed) "Record cancellation on original record and notify payer immediately.",
      regionalRow paper "Notice irregularity does not impair tax, assessment or penalty."]
  ⟨src,rows⟩
def countyTender (method : BillPayment.Tender) : TaxInstrument :=
  ⟨method,⟨2026,4,16⟩,true,.returned,true,true,true,(2700000,2300000),23000,3800,2650,true,
    true,⟨2026,4,16⟩,150000,⟨2026,4,10⟩,100000,65000,15000⟩
theorem partial_certificate_and_arrears :
    certificateTender (countyTender .certificate) = true ∧
    certificateTender {(countyTender .certificate) with accompanying := 64999} = false := by decide +kernel

structure PropertyCard where
  tender : TaxInstrument
  recurringCreditDevice : Bool
  issuerPurchasesOrAgent : Bool
  draftPurchaser : Bool
  namedOrAgreedLiable : Bool
  boardAccepts : Bool
  approvedContract : Bool
  presentationAcceptanceAndPaymentTerms : Bool
  reasonableSettlement : Bool
  reasonableDiscount : Bool
  otherAgreedTerms : Bool
  boardFee : Option Nat
  discountAndProvisionExpenses : Nat
  chargedBack : Bool
  deriving Repr, ToJson, FromJson
def cardTenderRows (src : String) (p : PropertyCard) : Plan RegionalEffect :=
  let x := p.tender
  let party := p.issuerPurchasesOrAgent || p.draftPurchaser
  let terms := p.presentationAcceptanceAndPaymentTerms && p.reasonableSettlement && p.reasonableDiscount && p.otherAgreedTerms
  let card := x.method==.card && p.recurringCreditDevice && p.namedOrAgreedLiable
  let ok := card && x.collectorAccepts && p.boardAccepts && p.approvedContract && party && terms
  let voided := card && (x.clearance==.returned || p.chargedBack)
  let charge := voided && x.failureNoticed
  ⟨src,[parcelTest card,parcelTest p.recurringCreditDevice,parcelTest p.issuerPurchasesOrAgent,
    parcelTest p.namedOrAgreedLiable,parcelTest p.draftPurchaser,regionalRow p.boardAccepts "Execute approved issuer or draft purchaser contract." ++
      parcelTest ok,parcelTest p.presentationAcceptanceAndPaymentTerms,parcelTest p.reasonableSettlement,
    parcelTest p.reasonableDiscount,parcelTest p.otherAgreedTerms,
    startsOn (ok && x.acceptedOn.valid && x.clearance==.complete && !voided) x.acceptedOn,
    regionalRow (ok && p.boardFee.isSome) "Board-approved usage charge and county costs to recover." ++
      regionalAmount (ok && p.boardFee.isSome) (p.boardFee.getD 0) ++ regionalAmount ok p.discountAndProvisionExpenses,
    regionalRow voided "Payment and receipt void. Cardholder obligation remains.",
    regionalRow charge "Collector may add board-approved §54986 fee to bill." ++
      regionalAmount charge (min x.failureChargeAuthorized x.processingNoticeCancellationCosts)]⟩

structure BillArrival where
  via : BillPayment.Remit
  due : Moment
  holidays : List Date
  declineAfterThirty : Bool
  applicationStatementOrClaim : Bool
  hourSpecified : Bool
  cancellationMarkAfterDeposit : Bool
  showsHour : Bool
  deriving Repr, ToJson, FromJson
def tooLateByMail (p : BillArrival) :=
  let cutoff : Moment := ⟨California.Statute.plusDays 30 p.due.day,p.due.minute⟩
  p.via.how==.mail && p.via.actualReceiptOrAcceptance.value>cutoff.value
def statutoryReceipt (p : BillArrival) : Option Date := do
  let x := p.via
  let received := x.actualReceiptOrAcceptance
  guard (momentOk received && momentOk p.due && x.ruleYear≥2026 && !x.redemptionUnder3707 &&
    x.properMethodAndSupportingEvidence && x.clearance==.complete &&
    [x.cancellationOrShippingDate,x.provedEarlierMail,x.verifiedSiteCompletion].all (fun d =>
      d.all (fun t => paidByDate received.day (some t))))
  if x.how==.siteOrTelephone then x.verifiedSiteCompletion
  else
    guard (x.how==.mail || x.how==.qualifiedCarrier)
    if x.how==.qualifiedCarrier then
      let next ← Returns.following (California.Statute.plusDays 1 p.due.day) p.holidays
      guard (p.holidays.all Date.valid && received.value≤(Moment.mk next 1020).value)
    guard (!(tooLateByMail p && p.declineAfterThirty))
    return (BillPayment.postage x.cancellationOrShippingDate x.provedEarlierMail).getD received.day
def arrivalRows (src : String) (p : BillArrival) : Plan RegionalEffect :=
  let x := p.via
  let day := statutoryReceipt p
  let post := x.how==.mail || x.how==.qualifiedCarrier
  let fallback := p.due.day
  let old := x.ruleYear<2026
  let permitted := p.applicationStatementOrClaim && x.how==.mail && x.properMethodAndSupportingEvidence && momentOk p.due
  let filed := BillPayment.postage x.cancellationOrShippingDate x.provedEarlierMail
  let mark := x.cancellationOrShippingDate
  let timed := permitted && p.hourSpecified && p.cancellationMarkAfterDeposit && mark.any Date.valid
  if src=="2513" then ⟨src,[startsOn (permitted && !p.hourSpecified && filed.any Date.valid) (filed.getD fallback),
    parcelTest timed,startsOn (timed && p.showsHour) (mark.getD fallback) ++
      regionalRow (timed && p.showsHour) "Deemed filed by statutory time on postmark date.",
    regionalRow (timed && !p.showsHour && paidByDate fallback mark) "Date-only postmark timely."]⟩
  else ⟨src,[startsOn (post && day.isSome) (day.getD fallback) ++ parcelTest (post && paidByDate fallback day) ++
    regionalRow (!old && !x.redemptionUnder3707 && tooLateByMail p) "Agency may decline receipt after 30 days." ++
    seek old "Use pre-2026 §2512. Missing postmark rule differs.",
    startsOn (!post && day.isSome) (day.getD fallback) ++ regionalRow (x.how==.designatedBank) "Apply EFT rules separately.",
    regionalRow x.redemptionUnder3707 "Deemed-receipt rules unavailable for §3707(a) redemption."]⟩
def stampedPayment : BillArrival :=
  ⟨BillPayment.sampleRemit true true,⟨⟨2026,4,10⟩,1020⟩,[],false,true,true,true,false⟩

structure CountyPostponement where
  controllerProgram : String
  paidController : Option Date
  lender2954Paid : Option Date
  duplicateAmount : Nat
  receivedLienNotice : Bool
  entered : Date
  ownershipChange : Option Date
  processed : Option Date
  recorded16182 : Option Date
  deriving Repr, ToJson, FromJson
def postponementRecordRows (src : String) (p : CountyPostponement) : Plan RegionalEffect :=
  let paid := p.paidController.any Date.valid && ["20602","20630","20639.6","20640.6"].contains p.controllerProgram
  let replica := paid && p.lender2954Paid.any Date.valid && p.duplicateAmount>0
  let day := OwnerRedemption.laterDate (p.paidController.getD p.entered) (p.lender2954Paid.getD p.entered)
  let transfer := p.receivedLienNotice && p.entered.valid && p.ownershipChange.any (fun d =>
    d.stamp>p.entered.stamp && p.processed.any (fun q => paidByDate q (some d)))
  if src=="2514" then ⟨src,[parcelTest paid,regionalRow paid "Record postponement. May use §3439 part of secured roll.",
    regionalRow replica "Notify auditor of claimant name, address and duplicate Controller amount.",
    regionalRow replica "Refund claimant." ++ regionalAmount replica p.duplicateAmount ++ dueOn replica (California.Statute.plusDays 60 day),
    regionalRow paid "Lender may retain ordinary payment method."]⟩
  else ⟨src,[regionalRow p.receivedLienNotice "Record postponement and Controller ID. Notify Controller of later ownership change." ++
    dueOn transfer (California.Statute.plusDays 60 (p.processed.getD p.entered)),
    regionalRow (p.recorded16182.any Date.valid) "Constructive notice to later buyers, mortgagees, lessees and lienors." ++
      startsOn (p.recorded16182.any Date.valid) (p.recorded16182.getD p.entered)]⟩
end TaxLaw.StateProcedureLaw
