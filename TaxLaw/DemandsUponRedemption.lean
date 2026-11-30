import TaxLaw.ValuedPartsOfTaxBill

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure ResidentSale where
  proposed : Date
  homeownerExemptionForLastAssessee : Bool
  latestBillSentToPremises : Bool
  reasonablePersonalAttempt : Option Date
  contactedOccupant : Bool
  warnedAuction : Bool
  explainedRedemption : Bool
  attemptedWrittenSaleAndImmediateContactNotice : Option Date
  bankruptcy : Bool
  actualReasonableContactCostsUnder54985 : Nat
  redemption : Option Date
  notice3691_4Recorded : Bool
  unsoldStillOnAbstract : Bool
  authorizedPartySearchAndMailCost : Nat
  statutoryRecorderCost : Nat
  publicationOrSaleNoticeDate : Option Date
  boardEstablishedFees54985 : Bool
  authorizedPublicationCostCollected : Nat
  deriving Repr, ToJson, FromJson
def occupantNotice (x : ResidentSale) :=
  x.proposed.valid && (x.homeownerExemptionForLastAssessee || x.latestBillSentToPremises)
def attemptedContact (x : ResidentSale) :=
  x.reasonablePersonalAttempt.any (fun d => d.valid &&
    civilDay d + 10 ≤ civilDay x.proposed && civilDay x.proposed ≤ civilDay d + 120)
def redemptionCosts (p : ResidentSale) : OwnerRedemption.SaleCharges :=
  let d := p.redemption.getD p.proposed
  let presale := p.redemption.any (fun t => t.valid && p.proposed.valid && t.stamp ≤ p.proposed.stamp)
  ⟨p.notice3691_4Recorded,presale && civilDay p.proposed ≤ civilDay d + 90,
   p.unsoldStillOnAbstract,if p.boardEstablishedFees54985 then p.authorizedPartySearchAndMailCost else 0,
   p.statutoryRecorderCost,if occupantNotice p then p.actualReasonableContactCostsUnder54985 else 0,
   if presale && p.boardEstablishedFees54985 && paidByDate d p.publicationOrSaleNoticeDate
      then p.authorizedPublicationCostCollected else 0⟩
def residentSaleRows (src : String) (p : ResidentSale) : Plan RegionalEffect :=
  let residence := occupantNotice p
  let met := residence && p.contactedOccupant
  let fallback := residence && !p.contactedOccupant && p.reasonablePersonalAttempt.isSome
  let written := p.attemptedWrittenSaleAndImmediateContactNotice.any (fun d =>
    paidByDate d p.reasonablePersonalAttempt && d.valid && civilDay d + 5 ≤ civilDay p.proposed)
  let c := redemptionCosts p
  let redeemed := p.redemption.any Date.valid
  let recorded := redeemed && c.section36914Recorded
  if src == "3704.7" then ⟨src,[
    regionalRow residence "Make reasonable in-person effort 10–120 days before sale." ++ seek (residence && !attemptedContact p) "Check timely contact.",
    regionalRow met "Explain auction unless redeemed." ++ parcelTest (met && p.warnedAuction),
    regionalRow met "Explain Part 7 redemption rights." ++ parcelTest (met && p.explainedRedemption),
    regionalRow fallback "Attempt written service at least five days before sale. Require immediate contact." ++ parcelTest (fallback && written),
    regionalAmount residence c.requiredPersonalContactCost,
    regionalRow true "Failure alone does not invalidate transfer of title.",
    regionalRow (residence && p.bankruptcy) "Tax deficiency notice under 11 USC §362(b)(9)(B)."]⟩
  else ⟨src,[
    regionalRow redeemed "Additional redemption charges including any subdivision (b) fee." ++
      regionalAmount redeemed (OwnerRedemption.extra c) ++ seek (recorded && !p.proposed.valid) "Verify sale date and charges.",
    regionalRow recorded "County general fund." ++ regionalAmount recorded c.lawfulNoticeCost,
    regionalRow recorded "County recorder." ++ regionalAmount recorded c.recorderUnder273613,
    regionalRow (recorded && (c.beforeProposedAndWithin90 || c.unsoldOnAbstract)) "County general fund." ++
      regionalAmount (recorded && (c.beforeProposedAndWithin90 || c.unsoldOnAbstract)) 15000,
    regionalAmount recorded c.requiredPersonalContactCost,
    regionalAmount redeemed c.authorized3702Or3798CostCollectedBeforeSale,
    regionalRow recorded "Notice void. Execute and record Controller rescission. Clerk acknowledges free.",
    regionalRow true "Board establishes party-notice and optional publication fees under Government Code §54985 ff."]⟩
def occupantSale : ResidentSale :=
  ⟨⟨2026,4,1⟩,false,true,some ⟨2025,12,15⟩,true,true,true,none,false,6000,some ⟨2026,1,1⟩,true,false,
    3500,900,none,true,0⟩
theorem entrant_ninety_day_fee :
    OwnerRedemption.extra (redemptionCosts occupantSale) = 25400 ∧
    OwnerRedemption.extra (redemptionCosts {occupantSale with redemption := some ⟨2025,12,31⟩}) = 10400 := by decide +kernel

structure ShortRedemption where
  recordShowsErrorWithIssuedCertificate : Bool
  necessary : Nat
  received : Nat
  paidOn : Date
  mailed : Option Date
  registeredOrCertifiedToOriginalLastKnownAddress : Bool
  unintendedError : Bool
  insufficiencyUnder4102 : Bool
  detailedBalance : Bool
  thirtyDayWarning : Bool
  fullShortfallPaid : Bool
  goodFaithBuyerOrEncumbranceForValue : Option Date
  proposedRollEntryOrAsOf : Date
  deriving Repr, ToJson, FromJson
def errorClaimOf (x : ShortRedemption) : OwnerRedemption.ErrorClaim :=
  let ok := x.registeredOrCertifiedToOriginalLastKnownAddress && x.unintendedError &&
    x.insufficiencyUnder4102 && x.detailedBalance && x.thirtyDayWarning
  ⟨x.recordShowsErrorWithIssuedCertificate,x.necessary-x.received,x.paidOn,if ok then x.mailed else none,
    x.proposedRollEntryOrAsOf,x.fullShortfallPaid,x.goodFaithBuyerOrEncumbranceForValue.any
      (fun d => d.valid && d.stamp < x.proposedRollEntryOrAsOf.stamp),false,
    x.goodFaithBuyerOrEncumbranceForValue.all Date.valid⟩
def shortSaleRows (src : String) (x : ShortRedemption) : Plan RegionalEffect :=
  let d := errorClaimOf x
  let result := (OwnerRedemption.correction d).toOption
  let mode := result.map (·.route)
  let transfer := mode == some .secured || mode == some .unsecuredAgainstOriginal
  let collectible := transfer || mode == some .mayCollect
  let posted := d.proper4114NoticeMailed.getD d.paid
  let deadline := dueOn collectible (California.Statute.plusDays 30 posted)
  let check := seek result.isNone "Verify dates, recorded error, underpayment and issued certificate."
  if src == "4114" then ⟨src,[
    dueOn result.isSome (Procedure.months d.paid 48) ++ regionalAmount collectible d.shortfallCents ++ check ++
      regionalRow (mode == some .noticeNeeded) "Send registered or certified notice to original assessee's last known address." ++
      regionalRow (mode == some .barred) "Notice period expired.",
    parcelTest x.unintendedError,parcelTest x.insufficiencyUnder4102,parcelTest x.detailedBalance,
    parcelTest x.thirtyDayWarning ++ deadline]⟩
  else ⟨src,[deadline ++ check ++ regionalAmount transfer d.shortfallCents ++
      regionalRow (mode == some .secured) "Enter date and collect on secured roll of notice assessment year." ++
      regionalRow (mode == some .unsecuredAgainstOriginal) "No lien. Use unsecured roll against original assessee.",
    regionalRow transfer "Note redemption deficiency, parcel and date on roll or referenced document including abstract."]⟩
def collectorError : ShortRedemption :=
  ⟨true,120000,99000,⟨2021,3,10⟩,some ⟨2025,3,10⟩,true,true,true,true,true,false,
   some ⟨2025,4,7⟩,⟨2025,4,10⟩⟩
theorem underpayment_owner_protection :
    OwnerRedemption.remedy (errorClaimOf collectorError) = .unsecuredAgainstOriginal ∧
    OwnerRedemption.remedy (errorClaimOf {collectorError with proposedRollEntryOrAsOf := ⟨2025,4,9⟩}) = .mayCollect ∧
    OwnerRedemption.remedy (errorClaimOf {collectorError with mailed := some ⟨2025,3,11⟩}) = .barred := by decide +kernel
end TaxLaw.StateProcedureLaw
