import TaxLaw.DeterminingAuctionPrice

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
structure TaxAgencyObjection where
  firstPublicationOrPosting : Date
  taxAgency : Bool
  revenueDistrict : Bool
  stateOrCity : Bool
  certifiedResolutionToCollector : Option Date
  certifiedResolutionToBoard : Option Date
  executedChapter8ProposalWithObjection : Bool
  includesOption : Bool
  proposedPrice : Nat
  minimum : Nat
  boardApprovedPrice : Nat
  lawfulProRata : Bool
  writtenApplicationToBoard : Option Date
  writtenObjectionAndPurchaseApplicationToCollector : Option Date
  describedFeeOrEasementAndNeededPublicUse : Bool
  buyer : CommunityBuyer
  writtenCommitmentToUse : Bool
  conditionsSet : Bool
  compliesConsolidatedOrDevelopmentPlan : Bool
  compliantArticlesOnFile : Bool
  meetsAdditionalRehabilitationOrReportingTerms : Bool
  defaultDate : Date
  nuisanceLien : Bool
  proposedSale : Date
  boardApproves : Bool
  deriving Repr, ToJson, FromJson
def beforeParcelDate (target : Date) (item : Option Date) :=
  target.valid && item.any (fun d => d.valid && d.stamp < target.stamp)
def agencyObjects (p : TaxAgencyObjection) :=
  let byFirst := beforeParcelDate p.firstPublicationOrPosting
  p.taxAgency && DefaultSale.objectAgency (byFirst p.certifiedResolutionToCollector && byFirst p.certifiedResolutionToBoard)
    p.revenueDistrict (p.executedChapter8ProposalWithObjection && !p.includesOption && p.proposedPrice ≥ p.minimum)
def nonprofitPurchaserReady (p : TaxAgencyObjection) :=
  communityCorporation p.buyer && (!p.conditionsSet ||
    (p.compliesConsolidatedOrDevelopmentPlan && p.compliantArticlesOnFile && p.meetsAdditionalRehabilitationOrReportingTerms))
def proposalOfDistrictRows (src : String) (p : TaxAgencyObjection) : Plan RegionalEffect :=
  let agency := agencyObjects p
  let byFirst := beforeParcelDate p.firstPublicationOrPosting
  let districtBar := DefaultSale.blockedByAgency agency p.revenueDistrict
    (byFirst p.writtenApplicationToBoard && (p.proposedPrice == p.boardApprovedPrice || p.lawfulProRata))
  let publicUse := (p.stateOrCity || p.taxAgency || p.revenueDistrict) && p.describedFeeOrEasementAndNeededPublicUse
  let timely := byFirst p.writtenObjectionAndPurchaseApplicationToCollector
  let nonprofit := communityCorporation p.buyer
  let ready := nonprofitPurchaserReady p
  let requested := nonprofit && p.writtenCommitmentToUse
  let eligibleOn := DefaultSale.heldUntil p.nuisanceLien p.defaultDate
  let mature := p.defaultDate.valid && p.proposedSale.valid && eligibleOn.stamp ≤ p.proposedSale.stamp
  let purchase := ready && mature && p.boardApproves
  let stop := fun b => regionalRow b "Do not proceed with auction."
  let residential := parcelTest (communityHousing p.buyer)
  let land := parcelTest (communityLand p.buyer)
  let rows := match src with
  | "3695" => [regionalRow agency "Objector retains lien and rights." ++
      regionalRow (p.firstPublicationOrPosting.valid && p.taxAgency && !agency)
        "Deemed consent. Sale cancels lien and rights and agency takes proper trust share.",
      stop districtBar]
  | "3695.4" => [regionalRow publicUse "May file objection and application with collector for public use.",stop (publicUse && timely)]
  | "3695.5" => [parcelTest requested,residential,land,stop (ready && requested && timely),
    regionalRow true "Use Chapter 8 definitions."]
  | "3791.4" => [regionalRow purchase "Nonprofit may purchase under Chapter 8." ++ startsOn p.defaultDate.valid eligibleOn,
    residential,land,regionalRow purchase "State terms and conditions in conveyance."]
  | _ => [regionalRow nonprofit "Board may set reporting and sale conditions for timely rehabilitation and maximum benefit." ++
    parcelTest (ready && p.conditionsSet),
    parcelTest (p.conditionsSet && p.compliesConsolidatedOrDevelopmentPlan),
    parcelTest (p.conditionsSet && p.compliantArticlesOnFile)]
  ⟨src,rows⟩
def agencyApplication (taxAgency : Bool) : TaxAgencyObjection :=
  let date := some (Date.mk 2026 5 29)
  let buyer := {lowIncomeAuction.buyer with incorporated5110 := !taxAgency}
  ⟨⟨2026,6,3⟩,taxAgency,false,false,date,date,false,false,800000,700000,800000,false,date,date,taxAgency,buyer,
    true,true,true,true,true,⟨2022,7,1⟩,true,⟨2026,7,31⟩,true⟩
theorem district_needs_executed_purchase (p : TaxAgencyObjection) (h : p.revenueDistrict)
    (noSale : p.includesOption || !p.executedChapter8ProposalWithObjection) : agencyObjects p = false := by
  simp [agencyObjects,DefaultSale.objectAgency,h] at *; grind
structure HearingRecipient where
  lastAssessee : Bool
  party4675 : Bool
  assessedRollSearch : Bool
  reasonableSearch : Bool
  located : Bool
  acknowledgmentOrWaiverFiled : Bool
  registeredToLastAddress : Option Date
  deriving Repr, ToJson, FromJson
def hearingNotification (day : Date) (p : HearingRecipient) :=
  let search := (!p.lastAssessee || p.assessedRollSearch) && (!p.party4675 || p.reasonableSearch)
  let sent := p.registeredToLastAddress.any fun d => d.valid && civilDay d+45 ≤ civilDay day
  (!p.lastAssessee && !p.party4675) || p.acknowledgmentOrWaiverFiled ||
    (search && ((p.located && sent) || (!p.located && p.party4675 && !p.lastAssessee)))
structure TaxAgreementHearing where
  day : Date
  allPortionsAndInterestedParties : List HearingRecipient
  includedAllParties : Bool
  noticeDescription : Bool
  assesseeCurrentOrLastRoll : Bool
  proposedTermsAndBuyer : Bool
  statedPrice : Bool
  datePlaceAndTime : Bool
  rightAndFindings : Bool
  issueWarning : Bool
  heldAllowingEvidenceInRecord : Bool
  substantialRecordEvidenceForFinding : Bool
  decision : Date
  boardApproves : Bool
  proposedPrice : Nat
  typicalProperAuctionValue : Nat
  toRedeem : Nat
  reasonableHearingCosts : Nat
  filedInCountySuperiorCourt : Option Date
  countyNamedAndGroundsStated : Bool
  courtFindsInadequateEvidenceOrOtherChapterFailure : Bool
  deriving Repr, ToJson, FromJson
def hearingContents (x : TaxAgreementHearing) :=
  x.noticeDescription && x.assesseeCurrentOrLastRoll && x.proposedTermsAndBuyer && x.statedPrice &&
    x.datePlaceAndTime && x.rightAndFindings && x.issueWarning
def landHearings (x : TaxAgreementHearing) : DefaultSale.Approval :=
  let timely := x.day.valid && x.day.stamp ≤ x.decision.stamp
  let notice := x.includedAllParties && x.allPortionsAndInterestedParties.all (hearingNotification x.day) && hearingContents x
  ⟨x.decision,x.decision.valid && x.boardApproves,timely && notice && x.heldAllowingEvidenceInRecord,
    x.substantialRecordEvidenceForFinding,x.proposedPrice,x.typicalProperAuctionValue,x.toRedeem⟩
def saleHearingRows (src : String) (x : TaxAgreementHearing) : Plan RegionalEffect :=
  let a := landHearings x
  let newRule := x.decision.valid && x.decision.year ≥ 2026
  let last := California.Statute.plusDays 45 x.decision
  let review := newRule && x.countyNamedAndGroundsStated && x.filedInCountySuperiorCourt.any (withinProgram x.decision last)
  let test := fun b => parcelTest (newRule && b)
  let row := regionalRow newRule
  ⟨src,[
    regionalRow (DefaultSale.boardApplies a) "Meets board approval test." ++
      regionalRow (!DefaultSale.boardApplies a) "Sale prohibited pending valid approval.",
    test (a.hearingProperlyNoticedAndHeld && a.statutoryFindingOnSubstantialEvidence && DefaultSale.oneFinding a),
    test (a.price ≥ a.typicalTaxSaleValue),test (a.typicalTaxSaleValue < a.toRedeem4102),
    test a.hearingProperlyNoticedAndHeld,
    test (x.includedAllParties && x.allPortionsAndInterestedParties.all (hearingNotification x.day)),
    row "Search assessee's delinquent to last equalized rolls. Reasonably seek parties of interest.",
    row "Written receipt or waiver excuses mail. Reasonable inability to locate interested party or nonreceipt preserves sale.",
    test (hearingContents x),test x.noticeDescription,test x.assesseeCurrentOrLastRoll,test x.proposedTermsAndBuyer,
    test x.statedPrice,test x.datePlaceAndTime,test x.rightAndFindings,test x.issueWarning,
    row "Warn judicial challenge may be limited to issues raised at hearing or in correspondence delivered by hearing.",
    row "Hear parties and include valuation or excess-proceeds evidence including writings before hearing.",
    row "Prospective buyer bears hearing and findings costs." ++ regionalAmount newRule x.reasonableHearingCosts,
    dueOn newRule last ++ regionalRow review "Judicial review petition procedurally timely.",
    regionalRow review "CCP §1094.5 administrative record and substantial evidence review. New evidence only under subdivision (e).",
    row "Give appearance or evidence participants written determination, review rights and deadlines.",
    regionalRow (review && x.courtFindsInadequateEvidenceOrOtherChapterFailure) "Court may vacate and remand.",
    regionalAmount newRule a.typicalTaxSaleValue]⟩
def agencyHearing : TaxAgreementHearing :=
  ⟨⟨2026,4,1⟩,[⟨true,true,true,true,true,false,some ⟨2026,2,15⟩⟩],true,true,true,true,true,true,true,true,
    true,true,⟨2026,4,10⟩,true,999999,1000000,1000001,85000,none,false,false⟩
theorem auction_below_redemption_exception :
    DefaultSale.boardApplies (landHearings agencyHearing) ∧
    DefaultSale.boardApplies (landHearings {agencyHearing with toRedeem := 1000000}) = false ∧
    DefaultSale.boardApplies (landHearings {agencyHearing with toRedeem := 1000000,proposedPrice := 1000000}) :=
  by decide +kernel
end TaxLaw.StateProcedureLaw
