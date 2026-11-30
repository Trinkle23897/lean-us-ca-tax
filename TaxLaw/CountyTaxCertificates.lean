import TaxLaw.TaxCertificates
import TaxLaw.JudgmentOnDeed

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
structure PriorCertificateHolder where
  certifiedNoticeOfDefaultAndRight : Bool
  received : Option Date
  sameTermsOffer : Bool
  waivedSameTerms : Bool
  latestExercisedOn : Option Date
  otherExercisedOn : Option Date
  toExercisingLatest : Bool
  toExercisingOther : Bool
  onSameTerms : Bool
  declinedHighestBid : Bool
  toHolderMatchingHighest : Bool
  deriving Repr, ToJson, FromJson
def priorCertificateTerms (declaration day : Date) (h : PriorCertificateHolder) : Bool :=
  let (six,one) := SaleProceeds.holderWindows declaration (h.received.getD declaration)
  let exercised := fun (fromDay limit : Date) (decision : Option Date) =>
    paidByDate day decision && decision.any (withinProgram fromDay limit)
  let notified := h.certifiedNoticeOfDefaultAndRight && h.received.any (withinProgram declaration day)
  let latest := exercised declaration six h.latestExercisedOn
  let other := h.received.any fun receipt => exercised receipt one h.otherExercisedOn
  let openWindow := day.stamp ≤ six.stamp || day.stamp ≤ one.stamp
  notified && h.sameTermsOffer &&
    (if latest then h.toExercisingLatest && h.onSameTerms
      else if other then h.toExercisingOther && h.onSameTerms
      else (!openWindow || h.waivedSameTerms) && (h.declinedHighestBid || h.toHolderMatchingHighest))
structure LocalCertificateSale where
  firstFiscal : Nat
  collectorRecommended : Bool
  resolution : Date
  discontinued : Option Date
  declaration : Date
  offerDate : Date
  bidDecision : Date
  lastAssignedYear : Nat
  includesPreviouslySoldTax : Bool
  separatelyAssessed : Bool
  securedOrSupplemental : Bool
  ownedByGovernment : Bool
  assigned : Nat
  assignedPenalty : Nat
  bulk : Bool
  recordedHazard : Bool
  priorBankruptcy : Bool
  priorCondemnation : Bool
  militaryReliefOrImpairment : Bool
  determinedParcelsFeesAndBidRules : Bool
  publishedAndSuppliedOnRequest : Bool
  discountUnderPublishedRules : Bool
  priorYearOutstandingHolder : Option PriorCertificateHolder
  price : Nat
  actuallySold : Bool
  outstandingCertificates : Nat
  outstandingAssignedPrincipal : Nat
  redemptionFundBalance : Nat
  amountDeposited : Nat
  countyAlternative4701 : Bool
  deriving Repr, ToJson, FromJson
def certificateProgram (p : LocalCertificateSale) :=
  p.collectorRecommended && paidByDate p.offerDate (some p.resolution) && Supp.fiscal p.resolution == p.firstFiscal
def certificateDetails (p : LocalCertificateSale) : SaleProceeds.Certificate :=
  let authority := certificateProgram p && p.discontinued.all Date.valid && !paidByDate p.offerDate p.discontinued &&
    p.determinedParcelsFeesAndBidRules && p.publishedAndSuppliedOnRequest
  let priority := p.priorYearOutstandingHolder.all (priorCertificateTerms p.declaration p.bidDecision)
  let eligible := p.separatelyAssessed && p.securedOrSupplemental && paidByDate p.offerDate (some p.declaration) &&
    p.lastAssignedYear ≤ Supp.fiscal p.offerDate && !p.includesPreviouslySoldTax && paidByDate p.bidDecision (some p.offerDate)
  ⟨authority && priority,eligible,p.ownedByGovernment,p.assigned,p.bulk,p.recordedHazard || p.priorBankruptcy ||
    p.priorCondemnation,p.militaryReliefOrImpairment,p.discountUnderPublishedRules,p.price,p.outstandingAssignedPrincipal,
    p.redemptionFundBalance⟩
def certificateSaleRows (src : String) (p : LocalCertificateSale) : Plan RegionalEffect :=
  let c := certificateDetails p
  let may := c.countyAuthorizedProceduresAndPriorRightsChecked && SaleProceeds.permissible c
  let placed := may && p.actuallySold
  let minimum := SaleProceeds.minimumReserve p.price c.principalAllOutstanding c.redemptionFund
  let deposit := p.amountDeposited
  let correct := placed && deposit ≤ p.price && minimum ≤ deposit && (minimum > 0 || deposit == 0)
  let canceled := certificateProgram p && paidByDate p.offerDate p.discontinued
  let previous := p.priorYearOutstandingHolder.isSome
  let received := p.priorYearOutstandingHolder.bind (·.received)
  let (six,one) := SaleProceeds.holderWindows p.declaration (received.getD p.declaration)
  let discounted := may && p.discountUnderPublishedRules && (SaleProceeds.special c || c.other4528c)
  let row := regionalRow (certificateProgram p && p.discontinued.all Date.valid && !canceled)
  let rows := match src with
  | "4505" => [regionalRow placed "Intangible right to collection on assigned delinquency.",
    regionalRow placed "Identify each parcel, purchase date, purchaser or successor, amount due and price. Exclude later years." ++
      regionalAmount placed (p.assigned+p.assignedPenalty) ++ regionalAmount placed p.price,
    regionalRow placed "County chooses physical certificate or book entry including electronic."]
  | "4511" => [row "May offer tax certificates.",
    regionalRow (canceled && p.outstandingCertificates > 0) "Continue this part except §4521.",
    regionalRow (canceled && p.outstandingCertificates > 0) "Maintain redemption fund.",
    regionalRow (canceled && p.outstandingCertificates == 0) "Pay collector for ordinary distribution." ++
      regionalAmount (canceled && p.outstandingCertificates == 0) p.redemptionFundBalance]
  | "4523" => [regionalAmount placed p.price,regionalRow placed "Minimum reserve instead of Chapter 3 Part 8 contribution." ++
    regionalAmount placed minimum ++ seek (placed && !correct) "Check actual deposit against minimum and existing reserve.",
    regionalRow placed "Invest as treasurer directs. County receives interest.",regionalAmount correct (p.price-deposit),
    regionalRow (correct && !p.countyAlternative4701) "Distribute balance as ordinary collections.",
    regionalRow (correct && p.countyAlternative4701) "Balance to county general fund."]
  | _ => [row "Before offering determine and publish terms.",row "Set offering size and parcels.",
    row "Determine necessary sale and record fees.",row "Set bid rules.",row "Publish decisions, fees and rules.",
    row "Supply to any requester.",regionalRow may "Collector may accept or reject bids subject to published terms.",
    regionalRow (!may) "Sale unavailable on these terms.",parcelTest (!p.securedOrSupplemental),parcelTest p.ownedByGovernment,
    parcelTest (p.assigned < 10000 && !p.bulk),parcelTest p.recordedHazard,parcelTest p.priorBankruptcy,parcelTest p.priorCondemnation,
    regionalRow discounted "Special discount sale or resale authorized under published terms.",
    regionalRow previous "Prefer prior holder. Certified notice and same-terms offer. Latest holder option during six months. Highest-bid first refusal until all discharged." ++
      dueOn (previous && p.declaration.valid) six ++ dueOn (previous && received.any Date.valid) one]
  ⟨src,rows⟩
def lowValueCertificate : LocalCertificateSale :=
  ⟨2024,true,⟨2024,8,1⟩,none,⟨2025,7,1⟩,⟨2025,8,1⟩,⟨2025,9,10⟩,2024,false,true,true,false,9900,1200,false,
    false,false,false,false,true,true,true,
    some ⟨true,some ⟨2025,8,3⟩,true,false,some ⟨2025,9,9⟩,none,true,false,true,false,false⟩,
    9200,true,2,100000,2999,276,false⟩
theorem latest_has_six_months :
    (certificateDetails lowValueCertificate).countyAuthorizedProceduresAndPriorRightsChecked = true ∧
    SaleProceeds.permissible (certificateDetails lowValueCertificate) = true := by decide +kernel
structure CertificatePayments where
  orderedPenaltyOrInterestAndPrincipal : List (Nat × Nat)
  eligibleCollection : Nat
  paymentOnPart : Bool
  holderRequestsDuplicate : Bool
  claimsLoss : Bool
  affidavitOfOwnershipAndLoss : Bool
  feeDetermined : Nat
  feePaid : Nat
  deriving Repr, ToJson, FromJson
def certificatePaidRows (src : String) (p : CertificatePayments) : Plan RegionalEffect :=
  let ledger := p.orderedPenaltyOrInterestAndPrincipal
  let (items,remaining) := SaleProceeds.oldestFirst p.eligibleCollection ledger
  let awards := ledger.zipIdx.map fun ((charge,debt),i) =>
    (charge+debt,items[2*i]?.getD 0 + items[2*i+1]?.getD 0)
  let dup := p.holderRequestsDuplicate && p.claimsLoss && p.affidavitOfOwnershipAndLoss && p.feePaid ≥ p.feeDetermined
  if src == "4531" then ⟨src,[parcelTest dup ++ regionalAmount p.holderRequestsDuplicate p.feeDetermined,
    regionalRow dup "Issue and mark duplicate. Record opposite sale." ++ regionalRow p.claimsLoss "Record reported loss even if duplicate denied."]⟩
  else ⟨src,[
    regionalRow true "Pay holders. Cancel fully satisfied certificates opposite sale entry." ++
      awards.flatMap (fun (due,paid) => regionalAmount (due == paid) paid),
    regionalRow true "Pay part and adjust certificate and record." ++
      awards.flatMap (fun (due,paid) => regionalAmount (paid>0 && paid<due) paid),
    regionalRow p.paymentOnPart "Limit payment to assigned portion. Adjust certificate and record.",
    regionalRow true "Pay oldest first. Keep delinquency on unredeemed certificates. Unallocated collection follows." ++ regionalAmount true remaining,
    regionalRow true "Penalty or plan interest, then principal, by certificate." ++ items.flatMap (regionalAmount true),
    regionalRow true "Overrides inconsistent distribution provisions."]⟩
theorem oldest_certificate_conserves (p : CertificatePayments) :
    let a := SaleProceeds.oldestFirst p.eligibleCollection p.orderedPenaltyOrInterestAndPrincipal
    a.1.sum + a.2 = p.eligibleCollection := SaleProceeds.tiers_conserve _ _
structure CertificateRedress where
  sold : Date
  interestEnd : Date
  countyRefundRatePPM : Nat
  interestYearDays : Nat
  price : Nat
  assignedTaxesAndAssessments : Nat
  previouslyPaid : Bool
  subsequentlyCanceledOtherThanPaid : Bool
  lienRemoved : Bool
  under2195Or4105_2OrBankruptcyOrder : Bool
  assignedStillUnpaid : Nat
  deededToAgencyChapter8 : Bool
  violation3441 : Bool
  holderRequestsRedress : Bool
  assignedPenaltyCanceledOtherThanPayment : Bool
  prefersCancellation : Bool
  redemptionCertificate4105_2 : Bool
  deriving Repr, ToJson, FromJson
def certificateRefundRows (src : String) (p : CertificateRedress) : Plan RegionalEffect :=
  let removed := p.lienRemoved && !p.under2195Or4105_2OrBankruptcyOrder && p.assignedStillUnpaid>0
  let harm := p.violation3441 && p.holderRequestsRedress
  let cancel := p.previouslyPaid || p.subsequentlyCanceledOtherThanPaid || removed || p.deededToAgencyChapter8 || harm
  let optional := !cancel && p.assignedPenaltyCanceledOtherThanPayment
  let time := paidByDate p.interestEnd (some p.sold) && p.interestYearDays > 0
  let days := civilDay p.interestEnd - civilDay p.sold
  let amount := fun (n : Nat) => (n : Rat) + (n : Rat)*days*p.countyRefundRatePPM/1000000/p.interestYearDays
  let full := fun b => regionalRow b "Cancel. Pay purchase price with refund-rate interest from fund." ++ measured (b && time) (amount p.price)
  let diff := optional && !p.prefersCancellation
  let owed := !cancel && !(optional && p.prefersCancellation) && p.redemptionCertificate4105_2 && p.assignedStillUnpaid > 0
  ⟨src,[full cancel ++ seek ((cancel || optional) && !time) "Check sale and payment dates and interest year basis.",
    parcelTest p.previouslyPaid,parcelTest p.subsequentlyCanceledOtherThanPaid,parcelTest removed,
    parcelTest p.deededToAgencyChapter8,parcelTest harm,regionalRow cancel "Notify holder promptly in writing.",
    regionalRow optional "Holder chooses remedy.",full (optional && p.prefersCancellation),
    regionalRow diff "Adjust certificate and record. Pay difference with interest." ++
      measured (diff && time && p.price ≥ p.assignedTaxesAndAssessments) (amount (p.price-p.assignedTaxesAndAssessments)) ++
      seek (diff && p.price < p.assignedTaxesAndAssessments) "Review discounted-price difference.",
    regionalRow owed "Pay remaining assigned amounts including §4103 immediately from fund." ++ regionalAmount owed p.assignedStillUnpaid,
    regionalRow true "Fund also available under §§3729, 3731, 4920 and 5103."]⟩
def canceledPenalty : CertificateRedress :=
  ⟨⟨2025,7,31⟩,⟨2026,7,31⟩,38000,365,145000,120000,false,false,false,false,120000,false,false,false,true,false,false⟩
end TaxLaw.StateProcedureLaw
