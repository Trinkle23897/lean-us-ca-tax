import TaxLaw.DeterminingAuctionPrice

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
structure BidProcess where
  price : PriceOfTaxSale
  becameSubjectToSale : Date
  notSubjectNow : Bool
  chapter8 : Bool
  failedLackOfAcceptableBids : Option Date
  sealedOffer : Date
  notice3702 : Date
  bidIsHighestEligible : Bool
  highestFailedBeforeDeadline : Bool
  nonresidentialCommercial : Bool
  previousAuctionSaleNotConsummated : Option Date
  scheduled : DefaultSale.Schedule
  closeAnnouncesNoMoreOffers : Bool
  closeAnnouncesEndOfBidding : Bool
  reasonablePublicAccess : Bool
  electronic : Bool
  computerBids : Bool
  collectorDeterminesLength : Bool
  officialCapacityOrStateOrCounty : Bool
  liabilityForCondition : Bool
  participationBlockedByThirdPartyDevice : Bool
  termsAnnounced : Option Date
  paymentMethod2502or2503_2or2504 : Bool
  bidEntryDeposit : Bool
  depositTowardSpecifiedParcels : Bool
  requiresCreditDeposit : Bool
  depositDue : Date
  depositCents : Nat
  minimumsForDeposit : List Nat
  deriving Repr, ToJson, FromJson
def readyToAuction (x : BidProcess) :=
  x.becameSubjectToSale.valid && x.price.auction.valid && x.becameSubjectToSale.stamp ≤ x.price.auction.stamp &&
    !x.notSubjectNow && !x.chapter8
def runnerAvailable (x : BidProcess) :=
  let prior := x.previousAuctionSaleNotConsummated.filter (fun d => d.valid && d.stamp < x.price.auction.stamp)
  if x.price.mode == .publicOffer then
    readyToAuction x && DefaultSale.backup x.price.auction false x.highestFailedBeforeDeadline x.nonresidentialCommercial prior
  else readyToAuction x && x.highestFailedBeforeDeadline && sealedPurchaser x.price.mode
def biddingProcedureRows (src : String) (x : BidProcess) : Plan RegionalEffect :=
  let m := x.price.mode
  let held := readyToAuction x
  let row := regionalRow held
  let sealed := held && sealedPurchaser m
  let standard := held && m == .publicOffer && x.reasonablePublicAccess
  let closed := standard && x.closeAnnouncesNoMoreOffers && x.closeAnnouncesEndOfBidding
  let useNet := standard && x.electronic
  let official := x.officialCapacityOrStateOrCounty && held
  let date := (x.failedLackOfAcceptableBids.map (Procedure.months · 72)).getD (Procedure.months x.becameSubjectToSale 48)
  let valid := x.failedLackOfAcceptableBids.all (withinProgram x.becameSubjectToSale x.price.auction)
  let rows := match src with
  | "3692" => [row "Attempt within four years. Repeat at least every six years after no acceptable bids." ++ dueOn (held && valid) date,
    regionalRow (sealed && !(m matches .unusable ..)) "May offer mineral interest at minimum.",
    regionalRow (sealed && (m matches .unusable ..)) "May offer at minimum. Adjacent buyer must seek combination.",
    regionalRow sealed "Use sealed offers. Highest eligible bidder." ++ parcelTest (sealed && x.bidIsHighestEligible) ++
      dueOn (sealed && x.sealedOffer.valid && x.notice3702.valid)
        (OwnerRedemption.laterDate (California.Statute.plusDays 30 x.sealedOffer) x.notice3702) ++
      regionalRow (sealed && runnerAvailable x) "May offer to runner-up at own bid.",
    row "Include 90-day reoffer in both notices. Notify new parties under §3701."]
  | "3692.1" => [row "Use chapter sale definitions.",dueOn closed x.scheduled.ends,parcelTest x.closeAnnouncesNoMoreOffers,
    parcelTest x.closeAnnouncesEndOfBidding,startsOn standard x.scheduled.starts,parcelTest standard]
  | "3692.2" => [parcelTest (useNet && x.computerBids && x.collectorDeterminesLength),
    regionalRow useNet "Permit computer bids.",regionalRow useNet "Let collector determine duration."]
  | _ => [row "Offered and sold as is.",regionalRow official "State, county and employees in official sale capacity protected.",
    regionalRow (official && x.liabilityForCondition) "No liability for known or unknown conditions, including assessment errors.",
    regionalRow (official && x.participationBlockedByThirdPartyDevice) "No liability for qualifying device failure."]
  ⟨src,rows⟩
def biddingTermsRows (src : String) (after : Bool) (x : BidProcess) : Plan RegionalEffect :=
  let sale := x.scheduled.starts
  let active := readyToAuction x && sale == x.price.auction && sale.year ≥ 2023 && decide (sale.year ≥ 2029) == after
  let publicAuction := active && x.price.mode == .publicOffer && x.reasonablePublicAccess
  let allowed := publicAuction && runnerAvailable x
  let previous := x.previousAuctionSaleNotConsummated.any (fun d => d.valid && (Procedure.months d 12).stamp < sale.stamp)
  let exception := fun b => regionalRow (allowed && b) "May offer to next highest bidder at that bid."
  let original := [exception x.nonresidentialCommercial,exception previous]
  let notice := x.termsAnnounced.any (fun d => d.valid && d.stamp < sale.stamp)
  let has := active && (x.bidEntryDeposit || x.depositTowardSpecifiedParcels || x.requiresCreditDeposit)
  let floor := actualBidFloor false x.price
  let approved := !x.requiresCreditDeposit || (x.scheduled.approvedCreditDue.any (fun due =>
      due.valid && x.scheduled.ends.valid && DefaultSale.noticeWindow 0 90 x.scheduled.ends due) && floor.any
     (fun n => DefaultSale.deposit n == x.depositCents))
  let deposit := has && approved && x.paymentMethod2502or2503_2or2504 && x.depositDue.valid &&
    (!x.requiresCreditDeposit || notice)
  let total := x.minimumsForDeposit.sum
  let credits := x.minimumsForDeposit.map (fun (n : Nat) => (x.depositCents : Rat)*n/total)
  let payment := deposit && x.depositTowardSpecifiedParcels
  ⟨src,[regionalRow publicAuction "Use highest bid, authorized collector-selected payment method and cutoff." ++
    dueOn publicAuction (x.scheduled.approvedCreditDue.getD x.scheduled.ends) ++
    seek (!active) "Check operative version and auction dates."] ++ (if after then [] else original) ++
    [regionalRow has "Collector may require deposit. Publish §3693.1 terms before sale." ++
      seek (has && !deposit) "Check method, amount, date and notice.",
    parcelTest (has && x.paymentMethod2502or2503_2or2504),regionalAmount has x.depositCents,dueOn has x.depositDue,
    parcelTest (has && (x.bidEntryDeposit || x.depositTowardSpecifiedParcels)),
    regionalRow (deposit && x.bidEntryDeposit) "Required to bid.",
    regionalRow payment "Apply toward specified purchases. Proportional allocation by minimum bid." ++
      credits.flatMap (measured (payment && total > 0)),
    regionalRow true (if after then "Operative January 1, 2029." else "Repeal January 1, 2029.")]⟩

structure AuctionFinish where
  scheduled : DefaultSale.Schedule
  postponed : Option Date
  publicAuction : Bool
  declaredAtOriginalTimePlace : Bool
  fullRedemptionReceived : Option Secured.Moment
  boardApprovedMinimum : Nat
  delinquencyWhole : Nat
  redeemedOrCanceledPartAfterMinimum : Nat
  partRedeemed4131 : Bool
  partCanceled4985 : Bool
  specialOrDirectChargeDecrease : Nat
  newCollectorMinimum : Option Nat
  bidHighest : Bool
  bid : Nat
  outcome : DefaultSale.Resolution
  deriving Repr, ToJson, FromJson
def acceptedMinimum (x : AuctionFinish) : Option Nat := do
  let basis := x.boardApprovedMinimum
  let price := x.newCollectorMinimum.getD basis
  guard (x.scheduled.starts.valid && price ≤ basis)
  if price == basis then return price
  let proportional := (x.partRedeemed4131 || x.partCanceled4985) &&
    0 < x.delinquencyWhole && x.redeemedOrCanceledPartAfterMinimum ≤ x.delinquencyWhole &&
    (basis-price)*x.delinquencyWhole ≤ basis*x.redeemedOrCanceledPartAfterMinimum
  let reduction := x.scheduled.starts.year ≥ 2026 && x.specialOrDirectChargeDecrease > 0
  guard (proportional || reduction)
  return price
def auctionConclusionRows (src : String) (x : AuctionFinish) : Plan RegionalEffect :=
  let s := x.scheduled
  let cutoff := DefaultSale.deadline s
  let valid := s.starts.valid && s.ends.valid && s.starts.stamp ≤ s.ends.stamp && s.businessClose < 1440 &&
    s.closed.all Date.valid && cutoff.isSome && x.fullRedemptionReceived.all momentOk &&
    s.approvedCreditDue.all (fun d => d.valid && DefaultSale.noticeWindow 0 90 s.ends d)
  let timely := cutoff.any (fun c => DefaultSale.beforeAuction c x.fullRedemptionReceived)
  let transfer := valid && !timely
  let paid := transfer && match x.outcome with
    | .fullPrice d => d.valid && s.starts.stamp ≤ d.stamp && s.approvedCreditDue.all (fun t => d.stamp ≤ t.stamp)
    | _ => false
  let lateCredit := transfer && s.approvedCreditDue.any fun due => match x.outcome with
    | .missedCredit => true | .fullPrice d => d.valid && due.stamp < d.stamp | _ => false
  let revival := s.approvedCreditDue.bind fun d => Returns.following (California.Statute.plusDays 1 d) s.closed
  let unsold := transfer && (x.outcome matches .notSold)
  let postpones := x.postponed.bind fun d =>
    if !valid || !d.valid || d.stamp < s.starts.stamp then none
    else if d == s.starts && x.publicAuction && x.declaredAtOriginalTimePlace then some false
    else DefaultSale.postponement x.publicAuction x.declaredAtOriginalTimePlace (civilDay d - civilDay s.starts)
  let price := acceptedMinimum x
  let offer := transfer && x.publicAuction && x.bidHighest && price.any (· ≤ x.bid)
  let endDay := dueOn valid ((cutoff.map (·.day)).getD s.starts)
  let row := regionalRow
  let rows := match src with
  | "3706" => [row offer "Sell to highest at fixed time and place, subject to sale authority and applicable owner floor." ++ endDay,
      regionalAmount price.isSome (price.getD 0) ++ seek price.isNone "Verify approved minimum and reduction.",
      parcelTest x.partRedeemed4131,parcelTest x.partCanceled4985,
      regionalAmount (s.starts.year ≥ 2026) x.specialOrDirectChargeDecrease]
  | "3706.1" => [row postpones.isSome "May postpone all or part.",
    row (postpones == some false) "Public declaration sufficient.",
    row (postpones == some true) "Repeat original party notifications."]
  | _ => [endDay ++ row valid "Right ends at close of preceding business day.",
    startsOn valid s.starts,row transfer "Taxpayer loses rights during auction.",
    startsOn (lateCredit && revival.isSome) (revival.getD s.starts) ++ row lateCredit "Right revives next business day.",
    row valid "Mailed payoff must actually arrive strictly before cutoff." ++ parcelTest (valid && timely),
    row paid "Full payment completes sale.",row unsold "Right revives on unsuccessful sale.",
    row transfer "Record holder loses legal and equitable interests." ++ row (lateCredit || unsold) "Restore all rights upon revival.",
    row true "§4671 ff. distribution unaffected.", row true "Applies to designees and remote sales."]
  ⟨src,rows⟩
def countyBidProcess (later : Bool) : BidProcess :=
  let y := if later then 2029 else 2028
  let d := Date.mk y 7 1
  ⟨{(bidAtSecondSale false) with auction := d},⟨2026,7,1⟩,false,false,none,⟨y,3,2⟩,⟨y,5,20⟩,
    true,true,true,none,⟨d,⟨y,7,3⟩,[],1020,some ⟨y,8,1⟩⟩,true,true,true,true,true,true,true,true,true,
    some ⟨y,5,1⟩,true,true,true,true,⟨y,6,3⟩,500000,[990000]⟩
def highestCountyOffer : AuctionFinish :=
  ⟨(countyBidProcess false).scheduled,some ⟨2028,7,9⟩,true,true,none,1000000,500000,50000,
   true,false,0,some 900000,true,1000000,.missedCredit⟩
theorem successor_bid_sunset :
    runnerAvailable (countyBidProcess false) ∧ runnerAvailable (countyBidProcess true) = false ∧
    acceptedMinimum highestCountyOffer = some 900000 ∧
    acceptedMinimum {highestCountyOffer with newCollectorMinimum := some 899999} = none := by decide +kernel
end TaxLaw.StateProcedureLaw
