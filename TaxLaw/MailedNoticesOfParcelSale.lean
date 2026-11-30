import TaxLaw.PublishedParcelDefaults

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
structure NoticeOfSale where
  firstPublished : Date
  sent : Date
  effective : Date
  holidays : List Date
  lastAssessee : Bool
  party4675 : Bool
  addressIdentified : Bool
  registeredToLastAddress : Bool
  certifiedToLastAddressReturnReceipt : Bool
  reasonableSearch : Bool
  examinedRollsDelinquencyToLastEqualized : Bool
  examinedLatestCountyAndAddressTelephoneDirectories : Bool
  containsSaleDetailsRedemptionAndSurplusRights : Bool
  received : Bool
  writtenReceiptOrWaiverFiled : Bool
  bankruptcy : Bool
  electronic : Bool
  bidMinimum : Nat
  depositRequired : Bool
  creditDue : Option Date
  deriving Repr, ToJson, FromJson
def mailedInWindow (p : NoticeOfSale) (low high : Nat) :=
  p.sent.valid && p.effective.valid && DefaultSale.noticeWindow low high p.sent p.effective
def parcelNoticeRows (src : String) (p : NoticeOfSale) : Plan RegionalEffect :=
  let power := src == "3365"
  let auction := src == "3701"
  let target := if power then p.lastAssessee else if auction then p.party4675 else p.party4675 || p.lastAssessee
  let waiver := src == "3799" && p.writtenReceiptOrWaiverFiled
  let mail := target && !waiver && (!auction || p.addressIdentified)
  let window := if power then p.effective.month == 7 && p.effective.day == 1 && p.firstPublished.valid &&
      p.sent.valid && DefaultSale.addressWindow p.firstPublished p.sent p.effective
    else mailedInWindow p 45 (if auction then 120 else 60)
  let search := p.reasonableSearch && (!power || p.examinedLatestCountyAndAddressTelephoneDirectories) &&
    (auction || !p.lastAssessee || p.examinedRollsDelinquencyToLastEqualized)
  let served := p.addressIdentified && window && (if auction then p.certifiedToLastAddressReturnReceipt &&
     p.containsSaleDetailsRedemptionAndSurplusRights else p.registeredToLastAddress)
  let right := OwnerRedemption.lastWorkingDay p.holidays p.effective 32
  let red := regionalRow true "Redemption ends at close of last business day before sale." ++
    dueOn (p.effective.valid && p.holidays.all Date.valid && right.isSome) (right.getD p.effective)
  let valid := regionalRow (target && p.party4675 && ((search && !p.addressIdentified) || (served && !p.received)))
    "Sale preserved despite unsuccessful reasonable search or nonreceipt."
  let effort := regionalRow (target && !waiver) "Conduct required address search." ++
    seek (target && !waiver && !search) "Check roll search, directories and efforts applicable to this recipient."
  let bankrupt := regionalRow (target && p.bankruptcy) "Notice of tax deficiency under 11 USC §362(b)(9)(B)."
  let check := parcelTest (mail && served) ++ seek (mail && !served) "Verify recipients, mailing method, contents and timing."
  let r := regionalRow true
  let rows := match src with
  | "3365" => [regionalRow mail "Send registered power and default notice after first publication, 21–35 days before July 1." ++
      effort ++ check,r "Inadequate search alone does not invalidate later sale.",bankrupt]
  | "3701" => [regionalRow mail "Certified with return receipt 45–120 days before sale. Include time, place, redemption price, cutoff and surplus rights." ++
      check ++ red,effort,valid,bankrupt]
  | "3799" => [regionalRow mail "Mail copy registered 45–60 days before effective date by portion and interested party." ++ check,
    effort,regionalRow (target && waiver) "Written waiver or acknowledgment excuses mailing." ++ valid]
  | _ => [r "Publish intended sale particulars.",
    r "State date, time and location." ++ regionalRow p.electronic "Give electronic address.",
    regionalRow p.electronic "Give public workstation locations and instructions for access and bidding.",
    r "Describe property.",r "Identify last assessee.",r "Minimum acceptable bid." ++ regionalAmount true p.bidMinimum,
    red,r "Identify §4675 right to claim excess over liens and costs.",r "Explain notice of excess to parties of interest.",
    r "Give subsequent sale date, time and location if unsold.",regionalRow p.depositRequired "State bidding deposit requirement.",
    regionalRow p.creditDue.isSome "Explain revival absent payment before closing on §3693.1 due date." ++
      dueOn (p.creditDue.any Date.valid) (p.creditDue.getD p.effective)]
  ⟨src,rows⟩
def parcelAddressee (power : Bool) : NoticeOfSale :=
  ⟨⟨2025,6,1⟩,⟨2025,6,10⟩,if power then ⟨2025,7,1⟩ else ⟨2025,8,5⟩,[],true,true,true,true,true,true,
    true,true,true,false,false,true,true,720000,true,some ⟨2025,9,20⟩⟩

structure PostponedLien where
  recorded16182 : Bool
  rollEntry2514 : Date
  expeditiouslyProcessed : Date
  taxDefaultOn : Option Date
  claimantOwnershipOrAddressChanged : Bool
  residential : Bool
  claimantKnownDeceased : Bool
  requiredSaleInformationRequested : Bool
  certifiedUnderPenaltyOfPerjury : Bool
  soldForTaxes : Bool
  taxesAndCountyClaim : Nat
  outstandingPostponementLoan : Nat
  minBidReducedAfterFailure : Bool
  toCountyAndController : Nat
  deriving Repr, ToJson, FromJson
def postponementLienRows (src : String) (p : PostponedLien) : Plan RegionalEffect :=
  let elapsed := p.rollEntry2514.valid && p.taxDefaultOn.any
    (fun d => d.valid && p.rollEntry2514.stamp < d.stamp && d.stamp ≤ p.expeditiouslyProcessed.stamp)
  let moved := p.residential && p.claimantOwnershipOrAddressChanged
  let notify := p.recorded16182 && p.expeditiouslyProcessed.valid && (elapsed || moved || p.claimantKnownDeceased)
  let needed := p.requiredSaleInformationRequested
  let bid := p.taxesAndCountyClaim+p.outstandingPostponementLoan
  let reduced := p.soldForTaxes && p.minBidReducedAfterFailure && bid > 0 && p.toCountyAndController ≤ bid
  let controller := (p.toCountyAndController : Rat)*p.outstandingPostponementLoan/bid
  if src == "3375" then ⟨src,[regionalRow notify "Collector or assessor notifies Controller as directed." ++
      dueOn notify (California.Statute.plusDays 60 p.expeditiouslyProcessed),parcelTest elapsed,parcelTest moved,parcelTest p.claimantKnownDeceased]⟩
  else ⟨src,[regionalRow (needed && p.certifiedUnderPenaltyOfPerjury) "Controller must furnish necessary sale information.",
    regionalRow needed "Collector or designee certifies need under penalty of perjury.",
    regionalRow true "Information closed to public inspection.",
    regionalRow p.soldForTaxes "Include outstanding loan in minimum." ++ regionalAmount p.soldForTaxes bid ++
      regionalRow reduced "Allocate payments to Controller and county in proportion." ++
      measured reduced controller ++ measured reduced ((p.toCountyAndController : Rat)-controller)]⟩
def deferredLienParcel : PostponedLien :=
  ⟨true,⟨2025,1,3⟩,⟨2025,7,5⟩,some ⟨2025,7,1⟩,false,true,false,true,true,true,800000,200000,true,550000⟩
structure BidCollection where
  accepted : Option Date
  amountBid : Nat
  receivedByDeadline : Nat
  negotiablePaperDulyPaidOn : Option Date
  due : Date
  asOf : Date
  actualSaleCost : Nat
  deposit : Nat
  certifiedNotice : Option Date
  paidOnCountyClaim : Nat
  deriving Repr, ToJson, FromJson
def failedBidRows (src : String) (p : BidCollection) : Plan RegionalEffect :=
  let accepted := paidByDate p.asOf p.accepted
  let start := p.accepted.getD p.asOf
  let paid := accepted && p.negotiablePaperDulyPaidOn.any (withinProgram start p.asOf)
  let missed := accepted && p.due.valid && start.stamp ≤ p.due.stamp &&
    p.due.stamp < p.asOf.stamp && p.receivedByDeadline < p.amountBid
  let (remainder,applied,lost) := DefaultSale.bidderClaim p.actualSaleCost p.deposit
  let debt := remainder-p.paidOnCountyClaim
  let mailed := missed && p.certifiedNotice.any (withinProgram p.due p.asOf)
  let last := California.Statute.plusDays 30 (p.certifiedNotice.getD p.asOf)
  let delayed := mailed && p.asOf.stamp > last.stamp && debt>0
  if src == "3452" then ⟨src,[regionalRow paid "Payment effective on acceptance." ++ startsOn paid start,
      regionalRow (accepted && !paid) "Retain deed pending payment of paper."]⟩
  else ⟨src,[regionalRow missed "County has actual-cost claim. Send immediate certified notice.",
    regionalRow missed "Notify bidder of voided bid.",regionalAmount missed p.actualSaleCost,
    regionalRow missed "Deduct first amount. Forfeit second." ++ regionalAmount missed applied ++ regionalAmount missed lost,
    dueOn mailed last ++ regionalAmount missed debt,
    regionalRow delayed "Any lawful collection including unsecured roll.",
    regionalRow delayed "Collector may exclude from bidding for up to five years."]⟩
def missingBid : BidCollection :=
  ⟨some ⟨2025,6,1⟩,1600000,0,none,⟨2025,6,30⟩,⟨2025,8,1⟩,60000,50000,some ⟨2025,7,1⟩,0⟩
theorem bid_deposit_reconciliation (p : BidCollection) :
    let (balance,used,lost) := DefaultSale.bidderClaim p.actualSaleCost p.deposit
    balance+used = p.actualSaleCost ∧ used+lost = p.deposit :=
  DefaultSale.bidder_account p.actualSaleCost p.deposit
structure ParcelDamage where
  defaulted : Bool
  actsTendingPermanentImpairment : Bool
  harmToCounty : Nat
  harmToOtherPublicAgencies : Nat
  collectorWithParcelInCountyRequests : Bool
  deriving Repr, ToJson, FromJson
def defaultImpairmentRows (src : String) (p : ParcelDamage) : Plan RegionalEffect :=
  let liable := p.defaulted && p.actsTendingPermanentImpairment
  let act := liable && p.collectorWithParcelInCountyRequests
  ⟨src,[regionalRow liable "Misdemeanor and civil damages." ++ regionalAmount liable (p.harmToCounty+p.harmToOtherPublicAgencies),
    regionalRow act "County district attorney shall prosecute.",
    regionalRow act "Sue in name of people for county damages." ++ regionalAmount act p.harmToCounty]⟩
end TaxLaw.StateProcedureLaw
