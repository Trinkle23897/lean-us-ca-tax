import TaxLaw.EffectOfTaxDeed

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
structure SaleChallenge where
  saleCompleted : Date
  deedOrAgreementExecuted : Date
  petition3731 : Option Date
  boardRefusedOn : Option Date
  commencedOn : Date
  deriving Repr, ToJson, FromJson
def challengesInTime (agreement : Bool) (p : SaleChallenge) :=
  p.deedOrAgreementExecuted.valid && p.commencedOn.valid &&
  if agreement then DefaultSale.withinYear p.deedOrAgreementExecuted p.commencedOn
  else p.saleCompleted.valid && p.saleCompleted.stamp ≥ 20120101 && p.deedOrAgreementExecuted.stamp ≥ p.saleCompleted.stamp &&
    p.petition3731.any Date.valid && p.boardRefusedOn.any Date.valid &&
    DefaultSale.mayChallenge p.deedOrAgreementExecuted p.petition3731 p.boardRefusedOn p.commencedOn
def deedChallengeRows (src : String) (p : SaleChallenge) : Plan RegionalEffect :=
  let agreement := src == "3809"
  let eligible := challengesInTime agreement p
  let permitted := regionalRow eligible "May commence invalidity or irregularity challenge."
  let first := dueOn p.deedOrAgreementExecuted.valid (Procedure.months p.deedOrAgreementExecuted 12)
  let excluded := regionalRow true "CCP §§351–358 excluded."
  let modern := p.saleCompleted.valid && p.saleCompleted.year ≥ 2012
  if agreement then ⟨src,[permitted ++ first,excluded]⟩ else
    ⟨src,[permitted ++ seek (!modern) "Check historical law for pre-2012 sale.",
    regionalRow modern "First petition to rescind under §3731." ++ first,
    dueOn (modern && p.boardRefusedOn.any Date.valid) (Procedure.months (p.boardRefusedOn.getD p.commencedOn) 12),
    excluded,parcelTest modern]⟩
def postRefusalSuit : SaleChallenge :=
  ⟨⟨2024,1,10⟩,⟨2024,1,20⟩,some ⟨2025,1,20⟩,some ⟨2025,3,1⟩,⟨2026,3,1⟩⟩
theorem two_year_windows :
    challengesInTime false postRefusalSuit ∧ challengesInTime true postRefusalSuit = false ∧
    challengesInTime false {postRefusalSuit with commencedOn := ⟨2026,3,2⟩} = false := by decide +kernel
structure TaxDeedOrder where
  coveredTaxDeed : Bool
  order : Date
  redemptionWithoutSale : Nat
  reimbursableExpenditure : Nat
  goodFaithPossession : Bool
  faciallyRegularTaxDeed : Bool
  enhancementFromPermanentImprovements : Nat
  paidAsOrdered : Option Date
  asOf : Date
  erroneousDescription : Bool
  newDeedExecutionAndDeliveryProved : Bool
  quietTitleFinal : Bool
  judgmentVoidingFinal : Option Date
  refundClaim : Option Date
  purchasePrice : Nat
  reimbursedTaxPenaltyCosts : Nat
  paidToCertificateHolder : Nat
  certificateFundBalance : Nat
  deriving Repr, ToJson, FromJson
def certificateMaximum (refund holder available : Nat) := min refund (min holder available)
def certificateFundStep (ok : Bool) (refund holder available : Nat) :=
  regionalRow ok "Holder owes no repayment. Collector may draw from Tax Certificate Redemption Fund up to this amount." ++
    regionalAmount ok (certificateMaximum refund holder available)
def deedPaymentRows (src : String) (x : TaxDeedOrder) : Plan RegionalEffect :=
  let when := Procedure.months x.order 6
  let ordered := x.coveredTaxDeed && paidByDate x.asOf (some x.order)
  let done := ordered && x.paidAsOrdered.any (withinProgram x.order when) && paidByDate x.asOf x.paidAsOrdered
  let missed := ordered && !done && when.stamp < x.asOf.stamp
  let (buyer,county) := DefaultSale.onOrder x.redemptionWithoutSale x.reimbursableExpenditure
    x.enhancementFromPermanentImprovements (x.goodFaithPossession && x.faciallyRegularTaxDeed)
  let newDeed := regionalRow missed
  let quiet := missed && x.newDeedExecutionAndDeliveryProved
  let judgment := x.coveredTaxDeed && paidByDate x.asOf x.judgmentVoidingFinal
  let day := x.judgmentVoidingFinal.getD x.asOf
  let last := Procedure.months day 12
  let timely := judgment && x.refundClaim.any (withinProgram day last) && paidByDate x.asOf x.refundClaim
  let refund := DefaultSale.recoverCounty x.purchasePrice x.reimbursedTaxPenaltyCosts
  let rows := match src with
  | "3728" => [regionalRow ordered "Determine no-sale redemption amount and order former owner or interested party to pay." ++
      dueOn ordered when ++ regionalAmount ordered x.redemptionWithoutSale,
    regionalRow ordered "Pay purchaser or successor including any qualifying enhancement." ++ regionalAmount ordered buyer,
    regionalRow ordered "Pay county for distribution as redemption money." ++ regionalAmount ordered county,
    regionalRow (ordered && !done) "Court may not void deed without payment in accordance with order."]
  | "3728.1" => [newDeed "Court orders new deed to designated original grantee or successor. Collector executes and delivers.",
    newDeed "Earliest undischarged lien year.",newDeed "Order particulars, court, case, date and amount." ++
      regionalAmount missed x.redemptionWithoutSale,newDeed "Recite nonpayment.",
    regionalRow (missed && x.erroneousDescription) "Use court-corrected description.",
    regionalRow quiet "Court quiets title." ++ regionalRow (quiet && x.quietTitleFinal)
      "Conclusive validity against parties and their successors."]
  | _ => [dueOn judgment last ++ regionalRow timely "Refund purchaser as overpayment." ++ regionalAmount timely refund,
    certificateFundStep timely refund x.paidToCertificateHolder x.certificateFundBalance]
  ⟨src,rows⟩
def courtFindsVoid (paid : Bool) : TaxDeedOrder :=
  ⟨true,⟨2025,1,30⟩,1100000,900000,true,true,400000,if paid then some ⟨2025,7,30⟩ else none,⟨2026,4,11⟩,
   false,!paid,!paid,if paid then some ⟨2025,10,1⟩ else none,if paid then some ⟨2026,1,31⟩ else none,1600000,
   if paid then 900000 else 0,58000,80000⟩
structure BoardDesignee where
  resolutionAuthorizesCountyOfficer : Bool
  enumeratesSectionAndRules : Bool
  requiresAuditorToRecordEachAct : Bool
  nonconsensualRescissionHearing : Bool
  deriving Repr, ToJson, FromJson
def boardDelegationRows (src : String) (p : BoardDesignee) : Plan RegionalEffect :=
  let ok := p.resolutionAuthorizesCountyOfficer && p.enumeratesSectionAndRules && p.requiresAuditorToRecordEachAct
  ⟨src,[regionalRow (ok && !p.nonconsensualRescissionHearing) "County officer may act within resolution." ++
    regionalRow p.nonconsensualRescissionHearing "Board itself must hear §3731(b).",
    parcelTest p.enumeratesSectionAndRules,regionalRow ok "Auditor records each act. Board may require review, periodic reports or both."]⟩
structure BoardRescission where
  purchaseDate : Date
  completed : Date
  deedRecorded : Date
  erroneousSale : Bool
  bonaFidePurchaserForValue : Bool
  bonaFideSubsequentEncumbrance : Bool
  writtenCounselConsent : Bool
  writtenPurchaserOrSuccessorConsent : Bool
  hearingBeforeBoard : Option Date
  certifiedReturnReceiptToLastAddress : Option Date
  noticeContents : Bool
  resolutionExecutedAndAcknowledged : Bool
  rescissionRecorded : Option Date
  price : Nat
  interestEnd : Date
  countyApportionedAnnualRatePPM : Nat
  interestYearDays : Nat
  refundedAmountForFund : Nat
  paidToCertificateHolder : Nat
  certificateFundBalance : Nat
  deriving Repr, ToJson, FromJson
def hearingInstead (x : BoardRescission) :=
  x.completed.year ≥ 2010 && x.noticeContents && x.hearingBeforeBoard.any (fun h =>
    h.valid && x.certifiedReturnReceiptToLastAddress.any
      (fun m => m.valid && m.stamp ≥ x.deedRecorded.stamp && civilDay m+45 ≤ civilDay h))
def permitsParcelRescission (x : BoardRescission) :=
  withinProgram x.purchaseDate x.deedRecorded x.completed && x.erroneousSale &&
    !x.bonaFidePurchaserForValue && !x.bonaFideSubsequentEncumbrance &&
    x.writtenCounselConsent && (x.writtenPurchaserOrSuccessorConsent || hearingInstead x)
theorem later_buyer_lien_protected (x : BoardRescission)
    (h : x.bonaFidePurchaserForValue || x.bonaFideSubsequentEncumbrance) :
    permitsParcelRescission x = false := by unfold permitsParcelRescission; grind
def rescissionRows (src : String) (p : BoardRescission) : Plan RegionalEffect :=
  let can := permitsParcelRescission p
  let consent := p.writtenPurchaserOrSuccessorConsent
  let hearing := p.completed.year ≥ 2010 && !consent
  let notice := regionalRow hearing
  let first := if consent then p.deedRecorded else p.hearingBeforeBoard.getD p.deedRecorded
  let recorded := can && p.resolutionExecutedAndAcknowledged && p.rescissionRecorded.any (fun d => d.valid && first.stamp ≤ d.stamp)
  let financial := recorded && p.interestEnd.valid && p.interestEnd.stamp ≥ p.purchaseDate.stamp && p.interestYearDays > 0
  let interest := (p.price : Rat)*p.countyApportionedAnnualRatePPM*
     (civilDay p.interestEnd - civilDay p.purchaseDate : Nat)/1000000/p.interestYearDays
  ⟨src,[regionalRow (can && consent) "May rescind with written consent.",
    parcelTest (!p.bonaFidePurchaserForValue),parcelTest (!p.bonaFideSubsequentEncumbrance),
    regionalRow (can && !consent) "May rescind without purchaser consent after noticed hearing.",
    notice "Board hearing required despite §3731.1.",notice "Notify purchaser or successor.",
    notice "Hearing date, time and place.",notice "Property description.",notice "Reason for rescission.",
    notice "Refund including §5151 county pool interest from purchase.",
    notice "Certified return receipt to last known address 45 days before hearing." ++ parcelTest (hearingInstead p),
    regionalRow recorded "Refund price with apportioned-rate interest." ++ measured financial (p.price+interest),
    regionalRow can "Collector executes. Consenting purchaser or successor also executes. Acknowledge and record free." ++
      regionalRow recorded "Deed void from outset. Restore default status.",
    certificateFundStep recorded p.refundedAmountForFund p.paidToCertificateHolder p.certificateFundBalance,
    parcelTest (p.completed.year ≥ 2010),regionalRow true "Petition board first for §3725 proceeding."]⟩
def boardHearsRescission : BoardRescission :=
  ⟨⟨2025,3,17⟩,⟨2025,3,18⟩,⟨2025,3,19⟩,true,false,false,true,false,
   some ⟨2026,1,20⟩,some ⟨2025,12,1⟩,true,true,some ⟨2026,3,1⟩,
   4000000,⟨2026,3,17⟩,42500,365,4170000,250000,1000000⟩
end TaxLaw.StateProcedureLaw
