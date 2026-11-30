import TaxLaw.PowerToSell

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

inductive RestrictedSale where
  | partMineral (holderOfOutstandingInterest : Bool)
  | undividedMineral (ownsAppurtenant : Bool)
  | unusable (adjacent requestedCombinationAssessorAndPlanner recordEasement : Bool)
  | publicOffer
  deriving Repr, DecidableEq, ToJson, FromJson
def sealedPurchaser : RestrictedSale → Bool
  | .partMineral yes | .undividedMineral yes => yes
  | .unusable adjacent combine easement => if adjacent then combine else easement
  | .publicOffer => false
structure PTPAccount where
  paymentsByController : Nat
  interest16183After20644And20644_5 : Nat
  lawfulFeesPenalties : Nat
  repaid : Nat
  deriving Repr, ToJson, FromJson
def securedPostponementBalance (p : PTPAccount) :=
  p.paymentsByController + p.interest16183After20644And20644_5 + p.lawfulFeesPenalties - p.repaid
structure PriceOfTaxSale where
  mode : RestrictedSale
  auction : Date
  defaultedTaxAndAssessment : Nat
  delinquentPenaltiesAndCosts : Nat
  redemptionPenaltyThroughSale : Nat
  fee4102 : Nat
  distinctAuthorizedSaleCosts : Nat
  loan : PTPAccount
  welfareExemptionGranted : Bool
  assessor110Appraisal : Option (Date × Nat)
  appraisalCosts : Nat
  failedChapter7AuctionAtFloor : Bool
  sameOrNextConsideringCurrentAssessmentOrUniqueFacts : Bool
  boardApprovedReplacement : Option Nat
  ownerDirectOrIndirect : Bool
  offer : Nat
  nonprofit : Option CommunityBuyer
  boardAllowsInstallments : Bool
  deriving Repr, ToJson, FromJson
def priceForRedemption (x : PriceOfTaxSale) :=
  OwnerRedemption.total x.defaultedTaxAndAssessment x.delinquentPenaltiesAndCosts x.redemptionPenaltyThroughSale x.fee4102
def ordinaryBidFloor (x : PriceOfTaxSale) := priceForRedemption x+x.distinctAuthorizedSaleCosts+securedPostponementBalance x.loan
def appraisedBidFloor (x : PriceOfTaxSale) : Option Nat := do
  let (day,amount) ← x.assessor110Appraisal
  guard (day.valid && x.auction.valid && day.stamp < x.auction.stamp && x.auction.stamp ≤ (Procedure.months day 12).stamp)
  return max (ordinaryBidFloor x) ((amount+1)/2)
def originalBidFloor (agreement : Bool) (x : PriceOfTaxSale) : Option Nat :=
  if !x.auction.valid then none
  else if agreement then some (ordinaryBidFloor x)
  else if x.mode != .publicOffer then none
  else if x.welfareExemptionGranted then appraisedBidFloor x else some (ordinaryBidFloor x)
def actualBidFloor (agreement : Bool) (x : PriceOfTaxSale) : Option Nat := do
  let basis ← originalBidFloor agreement x
  let can := x.failedChapter7AuctionAtFloor && (agreement || x.sameOrNextConsideringCurrentAssessmentOrUniqueFacts)
  let floor := if can then x.boardApprovedReplacement.getD basis else basis
  if !agreement && x.ownerDirectOrIndirect then
    if x.welfareExemptionGranted && floor < basis then none else some (max floor basis)
  else return floor
def propertyPriceRows (src : String) (p : PriceOfTaxSale) : Plan RegionalEffect :=
  let grant := src == "3698.7"
  let agreement := src == "3793.1"
  let eligible := agreement || ((p.mode == .publicOffer) && grant == p.welfareExemptionGranted)
  let original := originalBidFloor agreement p
  let applicable := actualBidFloor agreement p
  let ok := eligible && original.isSome
  let amount := regionalAmount ok
  let loan := p.loan
  let balance := securedPostponementBalance loan
  let details := [amount balance,amount loan.paymentsByController,amount loan.interest16183After20644And20644_5,
    amount loan.lawfulFeesPenalties,amount loan.repaid]
  let opening := amount (original.getD 0) ++ seek (eligible && applicable.isNone) "Verify sale date, appraisal and discounted welfare-property repurchase."
  let choice := ok && p.failedChapter7AuctionAtFloor && (agreement || p.sameOrNextConsideringCurrentAssessmentOrUniqueFacts)
  let lower := regionalRow choice "May choose another minimum with board approval." ++
    regionalRow (ok && applicable.isSome) "Applicable minimum after any authorized change." ++
    regionalAmount (ok && applicable.isSome) (applicable.getD 0)
  let welfare := [regionalRow ok "Assessor appraisal conclusively controls. Half value then appraisal cost reimbursed to county from proceeds." ++
    measured ok (((p.assessor110Appraisal.map Prod.snd).getD 0 : Nat)/(2 : Rat)) ++ amount p.appraisalCosts,
    amount (ordinaryBidFloor p)]
  let costs := [amount (priceForRedemption p),amount p.defaultedTaxAndAssessment,amount p.delinquentPenaltiesAndCosts,
    amount p.redemptionPenaltyThroughSale,amount p.fee4102,amount p.distinctAuthorizedSaleCosts]
  let ownerBar := regionalRow (ok && p.ownerDirectOrIndirect && p.offer < ordinaryBidFloor p)
    "Owner purchase below unreduced minimum prohibited. Do not transfer deed."
  if src == "3698" then ⟨src,[regionalRow true "Send board notice before sale.",regionalRow true "State intent and type.",
    regionalRow true "Describe property.",regionalRow true "State proposed minimum." ++
      regionalAmount applicable.isSome (applicable.getD 0)]⟩
  else if agreement then ⟨src,[opening,amount (p.defaultedTaxAndAssessment+p.delinquentPenaltiesAndCosts),
    amount (p.redemptionPenaltyThroughSale+p.fee4102),amount p.distinctAuthorizedSaleCosts,amount balance,lower,
    regionalRow (p.nonprofit.any communityCorporation) "Board may allow installment purchase." ++ parcelTest p.boardAllowsInstallments] ++ details⟩
  else ⟨src,[opening] ++ (if grant then welfare else []) ++ costs ++ details ++
    [regionalRow (p.mode != .publicOffer) "Restricted mineral and unusable-parcel dispositions excluded.",lower] ++
    (if grant then [] else [ownerBar])⟩
def bidAtSecondSale (grant : Bool) : PriceOfTaxSale :=
  ⟨.publicOffer,⟨2026,7,1⟩,800000,82000,145000,1500,18000,⟨95000,4000,700,20000⟩,grant,
   some (⟨2025,7,1⟩,6000000),7500,true,true,some 990000,false,1080000,some lowIncomeAuction.buyer,true⟩
theorem auction_owner_and_appraisal :
    actualBidFloor false (bidAtSecondSale false) = some 990000 ∧
    actualBidFloor false {(bidAtSecondSale false) with ownerDirectOrIndirect := true} = some 1126200 ∧
    originalBidFloor false (bidAtSecondSale true) = some 3000000 ∧
    originalBidFloor false {(bidAtSecondSale true) with auction := ⟨2026,7,2⟩} = none := by decide +kernel
end TaxLaw.StateProcedureLaw
