import TaxLaw.SaleAgreement
import TaxLaw.RedeemingInInstallments

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
open DefaultSale (Parcel commercial ordinaryYears blocked oldEnough noticeWindow)
inductive CommunityUse where
  | rehabilitateForSaleOrRent | buildForSaleOrRent | otherwiseServe | dedicateVacantForPublicUse | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure CommunityBuyer where
  incorporated5110 : Bool
  acquisitionPurpose : CommunityUse
  lowOrModerateIncome50093 : Bool
  repairsNeededToBring17920_3BuildingToStandard : Bool
  residentialSingleOrMultifamily : Bool
  vacantLand : Bool
  deriving Repr, ToJson, FromJson
def communityHousing (x : CommunityBuyer) :=
  x.residentialSingleOrMultifamily && x.lowOrModerateIncome50093 &&
    (x.acquisitionPurpose == .otherwiseServe || (x.acquisitionPurpose == .rehabilitateForSaleOrRent &&
      x.repairsNeededToBring17920_3BuildingToStandard))
def communityLand (x : CommunityBuyer) :=
  x.vacantLand && (x.acquisitionPurpose == .dedicateVacantForPublicUse ||
    (x.lowOrModerateIncome50093 && (x.acquisitionPurpose == .otherwiseServe || x.acquisitionPurpose == .buildForSaleOrRent)))
def communityCorporation (x : CommunityBuyer) := x.incorporated5110 && (communityHousing x || communityLand x)
structure RapidHousing where
  buyer : CommunityBuyer
  countyCityOrCombinedRequester : Bool
  taxesDelinquentSince : Date
  request : Date
  providesHousingDirectly : Bool
  ownerPrincipalHome : Bool
  formalResolutionWithBenefit : Bool
  planShowsUseAndService : Bool
  nonprofitAcquired : Bool
  acquiredDate : Date
  singleForLowIncomeOccupier : Bool
  equitySharingDeed : Bool
  conflictsWithOtherFundingOrLaw : Bool
  fmvAtFirstSale : Nat
  fmvAtResale : Nat
  initialPrice : Nat
  assistance : Nat
  improvementsValue : Nat
  downpayment : Nat
  netAppreciation : Nat
  deriving Repr, ToJson, FromJson
def publicHousingRequest (r : RapidHousing) : DefaultSale.HousingRequest :=
  ⟨r.buyer.residentialSingleOrMultifamily && (r.countyCityOrCombinedRequester || communityCorporation r.buyer),
    r.request.valid && r.taxesDelinquentSince.valid && (Procedure.months r.taxesDelinquentSince 36).stamp ≤ r.request.stamp,
    r.providesHousingDirectly && r.buyer.lowOrModerateIncome50093,r.ownerPrincipalHome,
    r.formalResolutionWithBenefit,r.planShowsUseAndService⟩
def equityAmounts (x : RapidHousing) : Option (Nat × Rat × Rat) := do
  let basis := min x.fmvAtFirstSale x.fmvAtResale
  guard (basis+x.assistance ≥ x.initialPrice)
  let subsidy := basis+x.assistance-x.initialPrice
  guard (x.fmvAtFirstSale > 0 && subsidy ≤ x.fmvAtFirstSale)
  let share := (x.netAppreciation : Rat)*subsidy/x.fmvAtFirstSale
  return (subsidy,subsidy+share,x.improvementsValue+x.downpayment+x.netAppreciation-share)
def communityPurchaseRows (src : String) (x : RapidHousing) : Plan RegionalEffect :=
  let b := x.buyer
  let q := publicHousingRequest x
  let valid := DefaultSale.housing q
  let nonprofit := valid && x.nonprofitAcquired && b.incorporated5110 && x.acquiredDate.valid && x.request.stamp ≤ x.acquiredDate.stamp
  let shares := nonprofit && x.singleForLowIncomeOccupier && x.equitySharingDeed
  let apply := shares && !x.conflictsWithOtherFundingOrLaw
  let amounts := equityAmounts x
  let ok := apply && amounts.isSome
  let (subsidy,recapture,owner) := amounts.getD (0,0,0)
  if src == "3772.5" then ⟨src,[regionalRow true "Chapter definitions.",parcelTest b.lowOrModerateIncome50093,
    parcelTest (communityCorporation b),parcelTest (communityHousing b),parcelTest (communityLand b),
    parcelTest b.repairsNeededToBring17920_3BuildingToStandard]⟩
  else ⟨src,[regionalRow valid "Eligible request for accelerated public auction.",
    parcelTest q.delinquentAtLeast3,parcelTest q.directlyHousesLowIncome,parcelTest (!q.ownerPrincipalHome),
    parcelTest (q.formalResolutionWithBenefit && q.planShowsUseAndService),
    parcelTest q.formalResolutionWithBenefit,parcelTest q.planShowsUseAndService,
    regionalRow valid "Include in next scheduled auction subject to other applicable law.",
    regionalRow (nonprofit && !shares) "Restrict deed to low-income housing for at least thirty years." ++
      dueOn (nonprofit && !shares) (Procedure.months x.acquiredDate 360),
    regionalRow shares "Equity-sharing deed may replace thirty-year covenant.",
    seek (shares && !apply) "Apply rules to extent consistent with other funding and law.",
    regionalRow ok "Owner retains first amount. Organization recaptures second to assist low-income homebuyers." ++
      measured ok owner ++ measured ok recapture,
    regionalAmount ok subsidy ++ seek (apply && !ok) "Review negative subsidy, assistance and denominator.",
    [clause ok False (.percent (100*subsidy) x.fmvAtFirstSale)],
    regionalRow true "Consistent laws still apply."]⟩
def lowIncomeAuction : RapidHousing :=
  ⟨⟨true,.rehabilitateForSaleOrRent,true,true,true,false⟩,false,⟨2021,4,12⟩,⟨2024,5,10⟩,true,false,true,true,
   true,⟨2025,8,5⟩,true,true,false,40000000,50000000,35000000,1000000,2000000,3000000,8000000⟩
theorem restricted_buyer_resale :
    equityAmounts lowIncomeAuction = some (6000000,7200000,11800000) ∧
    equityAmounts {lowIncomeAuction with fmvAtResale := 35000000, netAppreciation := 0} =
      some (1000000,1000000,5000000) := by decide +kernel

structure SaleAuthority where
  land : Parcel
  housing : Option RapidHousing
  planForYear : Option RedemptionInstallment
  majorityProvidedPostponementForEligiblePre2017Claim : Bool
  delayedUnderCountyProcedure : Bool
  bankruptcy : Bool
  soldPortion : Bool
  noticeDate : Date
  originalTaxes : Nat
  remainingTaxesAfterCorrectionCancellationOrRedemption : Option Nat
  amountToRedeemAtPublication : Nat
  streetAddressOnRoll : Bool
  deriving Repr, ToJson, FromJson
def saleFactsOn (x : SaleAuthority) (d : Date) : Parcel :=
  let housing := match x.housing with
    | some r => if r.request.valid && r.request.stamp ≤ d.stamp then some (publicHousingRequest r) else none
    | none => x.land.housingRequest
  let plan := x.planForYear.map fun r => {r with evaluated := ⟨d,1⟩}
  {x.land with
    proposal := d, housingRequest := housing,
    allOtherStaysAndDatesResolved := x.land.allOtherStaysAndDatesResolved && plan.all (fun r =>
      r.defaultDate == x.land.defaulted && installmentEvidence r &&
        (installmentStep r == 0 || installmentStageReady r || landfillStay r)),
    currentProtectedInstallmentPlan := x.land.currentProtectedInstallmentPlan || plan.any ongoingInstallments}
def ordinarySaleOn (p : Parcel) : Date :=
  let d := Procedure.months p.defaulted (12*ordinaryYears p)
  if ordinaryYears p == 5 then Procedure.later d (p.unrepairedDeclaredAreaDisaster.map (Procedure.months · 60)) else d
def authorityEvaluable (p : Parcel) :=
  p.defaulted.valid && p.defaulted.year ≥ 2005 && p.proposal.valid && p.defaulted.stamp ≤ p.proposal.stamp &&
    p.allOtherStaysAndDatesResolved && p.unrepairedDeclaredAreaDisaster.all (fun d => d.valid && d.stamp ≤ p.proposal.stamp)
def ordinaryMaySell (p : Parcel) :=
  authorityEvaluable p && !blocked p && (ordinarySaleOn p).stamp ≤ p.proposal.stamp
def fastMaySell (p : Parcel) := authorityEvaluable p && DefaultSale.fast p
def propertyPowerRows (src : String) (x : SaleAuthority) : Plan RegionalEffect :=
  let d := x.land.proposal
  let p := saleFactsOn x d
  let normal := ordinaryMaySell p
  let fast := fastMaySell p
  let power := normal || fast
  let delay := x.majorityProvidedPostponementForEligiblePre2017Claim && x.delayedUnderCountyProcedure
  let five := oldEnough p 5
  let mail := normal && commercial p && !five
  let validNotice := mail && x.noticeDate.valid && noticeWindow 45 120 x.noticeDate d
  let warning := seek (!authorityEvaluable p) "Verify default, tolling, stays and applicable statutory version."
  let bankrupt := regionalRow (power && x.bankruptcy) "Tax deficiency notice under 11 USC §362(b)(9)(B)."
  let required := regionalRow power
  let part := regionalRow (power && x.soldPortion) "Remainder redeemable. Value separately under §§4131 ff."
  match src with
  | "3691" => ⟨src,[
    regionalRow (normal && !delay) "Power and duty to attempt sale under §3692. May sell parts across parcel lines. Any buyer." ++
      startsOn (authorityEvaluable p) (ordinarySaleOn p) ++ warning,
    regionalRow x.majorityProvidedPostponementForEligiblePre2017Claim "County may delay and cancel additions." ++
      regionalRow delay "Sale delayed.",
    parcelTest p.ordinanceFiveYears,parcelTest (commercial p),
    parcelTest (p.dwellingOrLandWithConstructedUnit && p.intendedOrUsedPermanentOrZonedResidence),
    parcelTest p.usedAndZonedCommercialAgriculture,part,
    regionalRow normal "Give statutory notice including §§3704 and 3704.5.",
    regionalRow mail "Also mail published information under Civil Code §2924b(c)(1) by notice date." ++ dueOn validNotice x.noticeDate,
    regionalRow mail "Notify §2924b(c)(2) parties.",regionalRow mail "Notify §2924b(c)(3) taxing agencies.",
    regionalRow mail "Notify beneficiaries, mortgagees, assignees and vendees.",
    parcelTest mail,parcelTest validNotice ++ seek (mail && !validNotice) "Select notice date 45–120 days before sale.",
    regionalRow mail "Deem recording date thirty days before notice date.",
    regionalRow mail "Treat tax lien as foreclosed security.",bankrupt,
    regionalRow (fast && !delay) "Power to offer any portion at next sale to any buyer.",part,
    regionalRow (fast && p.vacantDevelopedResidential) "Give actual certified notice if owner identifiable. Nonreceipt preserves power.",
    regionalRow (fast && p.vacantDevelopedResidential) "Use §3704.7 notice procedure.",
    parcelTest (p.defaulted.stamp ≥ 20050101)]⟩
  | "3691.1" => ⟨src,[required "Execute Controller form upon attachment. Free clerk acknowledgment." ++ warning,bankrupt]⟩
  | _ => ⟨src,[required "Specify notice particulars." ++ warning,
    required (if five then "Five-year default." else if normal then "Commercial three-year default."
      else "Accelerated three-year default. Verify statutory description of request."),
    required "State proper assessment and levy.",required "State subject to sale for nonpayment.",
    regionalAmount power (x.remainingTaxesAfterCorrectionCancellationOrRedemption.getD x.originalTaxes),
    required "Give metes and bounds or lot-block-tract description."]⟩
def acceleratedParcel : SaleAuthority :=
  ⟨⟨⟨2021,7,1⟩,⟨2025,8,5⟩,true,true,false,false,false,none,true,none,false,false,true⟩,
    some lowIncomeAuction,none,false,false,false,false,⟨2025,5,18⟩,450000,some 400000,580000,true⟩
theorem protected_installments_bar_both_routes (p : Parcel) (h : p.currentProtectedInstallmentPlan) :
    ordinaryMaySell p = false ∧ fastMaySell p = false := by
  simp [ordinaryMaySell,fastMaySell,DefaultSale.fast,blocked,h]
end TaxLaw.StateProcedureLaw
