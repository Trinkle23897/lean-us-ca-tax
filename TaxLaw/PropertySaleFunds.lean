import TaxLaw.CountyTaxCertificates

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure RollRevenue where
  contraryContext : Bool
  revenueDistrict : Bool
  taxingAgency : Bool
  annualRollAssessment : Bool
  missingOwnershipStatementPenalty : Nat
  unsecured : Bool
  delinquentListCosts : Nat
  boardRestricted : Bool
  deriving Repr, ToJson, FromJson
def rollRevenueRows (src : String) (p : RollRevenue) : Plan RegionalEffect :=
  let included := !p.contraryContext
  let penalty := p.missingOwnershipStatementPenalty
  let restricted := regionalRow p.boardRestricted
  if src == "4651" then ⟨src,[regionalRow (included && (p.revenueDistrict || p.taxingAgency || p.annualRollAssessment)) "Included in fund.",
    parcelTest (included && p.revenueDistrict),parcelTest (included && p.taxingAgency),parcelTest (included && p.annualRollAssessment)]⟩
  else if src == "4653.7" then ⟨src,[regionalRow (penalty>0) "County general fund." ++ regionalAmount true penalty,
    regionalRow (p.unsecured && penalty>0) "Includes unsecured roll."]⟩
  else ⟨src,[regionalAmount true p.delinquentListCosts ++ restricted "Restricted fund. Only these uses." ++
    regionalRow (!p.boardRestricted) "County general fund.",restricted "Improve delinquency information.",
    restricted "Redemption systems.",restricted "Monthly §4108 settlements.",restricted "Collector tax collection."]⟩

/-- Amounts for one separately valued parcel or portion actually sold. Costs are distinct. -/
structure ParcelProceeds where
  soldUnder3691ToPrivateOrAgency : Bool
  transaction : PriceOfTaxSale
  collected : Nat
  contact3704_7 : Nat
  notices3701And3799 : Nat
  advertisingRecordingAndOther : Nat
  assessmentAmounts : List Nat
  rateFiscalYear : Nat
  taxRates : List Nat
  currentIncludingAgencyImputedAndCharges : Nat
  deriving Repr, ToJson, FromJson
def parcelCostTotal (p : ParcelProceeds) :=
  15150+p.contact3704_7+p.notices3701And3799+p.advertisingRecordingAndOther
def parcelDebtPaid (p : ParcelProceeds) : Rat × Rat :=
  let x := p.transaction
  let redeemed := priceForRedemption x
  let postponed := securedPostponementBalance x.loan
  let total := redeemed+postponed
  let money := min total (p.collected-parcelCostTotal p)
  let reduced := x.failedChapter7AuctionAtFloor &&
    x.boardApprovedReplacement.any (· < (originalBidFloor false x).getD (ordinaryBidFloor x))
  let ordinary : Rat := if reduced && total>0 then (money : Rat)*redeemed/total else (min money redeemed : Nat)
  (ordinary,money-ordinary)
def parcelFundRows (src : String) (p : ParcelProceeds) : Plan RegionalEffect :=
  let ok := p.soldUnder3691ToPrivateOrAgency
  let state := SaleProceeds.stateFee p.collected
  let net := p.collected-state
  let conflict := p.contact3704_7>0 && net>0 && net<15000+p.contact3704_7
  let caution := seek (ok && conflict) "Individual post-state cap. Resolve competing county reimbursements before payment."
  let x := p.transaction
  let loan := x.loan
  let past := priceForRedemption x + securedPostponementBalance loan
  let afterPast := p.collected-parcelCostTotal p-past
  let eligible := ok && x.auction.valid && p.collected≥parcelCostTotal p &&
    x.distinctAuthorizedSaleCosts == parcelCostTotal p
  let (ordinary,ptp) := parcelDebtPaid p
  let base := x.defaultedTaxAndAssessment
  let shares := eligible && p.assessmentAmounts.sum≤base && (ordinary==0 || base>0)
  let taxes := ordinary-ordinary*p.assessmentAmounts.sum/base
  let rates := shares && ((p.rateFiscalYear+1 == Supp.fiscal x.auction && p.taxRates.sum>0) || taxes==0)
  let amount := regionalAmount ok
  let rows := match src with
    | "4672" => [regionalRow ok "State general fund per parcel or portion." ++ amount 150,amount state]
    | "4672.1" => [regionalRow ok "County general fund sale cost." ++ amount 15000,amount (SaleProceeds.countyFee net) ++ caution]
    | "4672.3" => [regionalRow ok "Collector's actual reasonable personal-contact cost." ++ amount p.contact3704_7,
      amount (min net p.contact3704_7) ++ caution]
    | _ => [regionalAmount eligible (p.collected-parcelCostTotal p) ++
      seek (ok && !eligible) "Reconcile date, fees, contact, advertising and cash before apportionment.",
      regionalRow eligible "Include entitled agencies. Redemption and postponement together." ++ measured eligible (ordinary+ptp),
      seek (eligible && !shares) "Reconcile assessments and tax principal due at sale." ++
        p.assessmentAmounts.flatMap (fun (n : Nat) => measured shares (ordinary*n/base)),
      seek (shares && !rates) "Supply prior fiscal year fund rates." ++
        p.taxRates.flatMap (fun (n : Nat) => measured rates (taxes*n/p.taxRates.sum)),
      regionalRow eligible "To Controller. Reduced minimum after failed sale apportioned under §3376(d)." ++ measured eligible ptp,
      regionalRow eligible "Distribute current year under Chapter 1a, including imputed agency levy. Retain excess in trust." ++
        regionalAmount eligible (min afterPast p.currentIncludingAgencyImputedAndCharges) ++
        regionalAmount eligible (afterPast-p.currentIncludingAgencyImputedAndCharges),
      amount (securedPostponementBalance loan),amount loan.paymentsByController,amount loan.interest16183After20644And20644_5,
      amount loan.lawfulFeesPenalties,amount loan.repaid]
  ⟨src,rows⟩
def secondSaleProceeds : ParcelProceeds :=
  ⟨true,bidAtSecondSale false,1080000,800,1300,750,[80000,60000],2025,[70,30],25000⟩
theorem reduced_bid_shares_controller :
    (parcelDebtPaid secondSaleProceeds).2 = (1062000 : Rat)*79700/1108200 ∧
    (parcelDebtPaid secondSaleProceeds).1+(parcelDebtPaid secondSaleProceeds).2 = 1062000 := by decide +kernel

structure SurplusNotice where
  sale : Date
  excess : Nat
  knownAddress : Bool
  missingAddressAfterSearch : Bool
  searchCost : Nat
  mailingCost : Nat
  publicationCost : Nat
  deriving Repr, ToJson, FromJson
def surplusPublish (p : SurplusNotice) :=
  SaleProceeds.needNotice p.excess && p.missingAddressAfterSearch && p.publicationCost<p.excess
def surplusCosts (p : SurplusNotice) :=
  if SaleProceeds.needNotice p.excess then p.searchCost +
    (if p.knownAddress then p.mailingCost else 0) + (if surplusPublish p then p.publicationCost else 0)
  else 0
def surplusNoticeRows (src : String) (p : SurplusNotice) : Plan RegionalEffect :=
  let need := SaleProceeds.needNotice p.excess
  let byDay := California.Statute.plusDays 90 p.sale
  let publish := surplusPublish p
  let cost := surplusCosts p
  ⟨src,[regionalRow need "Notify parties of right to claim.",
    regionalRow need "Make reasonable search for names and last known mailing addresses. Mail written notice to known addresses." ++ dueOn (need && p.sale.valid) byDay,
    regionalRow publish "Start publication in county general circulation paper weekly for three successive weeks." ++
      dueOn (publish && p.sale.valid) byDay ++ regionalRow (need && p.missingAddressAfterSearch && !publish) "Publication excused on cost.",
    regionalRow need "County general fund notice costs. Balance for claims." ++ regionalAmount need (min cost p.excess) ++
      regionalAmount true (p.excess-cost) ++ seek (cost>p.excess) "Notice expense exceeds proceeds."]⟩
structure CountyClaimOfficer where
  countyOfficer : Bool
  authorizedByResolution : Bool
  enumeratesThisAct : Bool
  rulesAndProcedures : Bool
  auditorMustRecord : Bool
  boardReview : Bool
  periodicReports : Bool
  deriving Repr, ToJson, FromJson
def claimOfficer (p : CountyClaimOfficer) :=
  p.countyOfficer && p.authorizedByResolution && p.enumeratesThisAct && p.rulesAndProcedures && p.auditorMustRecord
def claimOfficerRows (src : String) (p : CountyClaimOfficer) : Plan RegionalEffect :=
  let ok := claimOfficer p
  ⟨src,[regionalRow ok "Officer may perform enumerated §4675 act for board.",
    parcelTest (p.enumeratesThisAct && p.rulesAndProcedures),regionalRow ok "County auditor records each act.",
    regionalRow (ok && p.boardReview) "Board review." ++ regionalRow (ok && p.periodicReports) "Report periodically."]⟩

/-- One claimant. Prior allowed liens include all higher ranks. The denominator includes all interests of equal rank at sale. -/
structure SaleBalanceClaim where
  notice : SurplusNotice
  claim : SaleProceeds.Claim
  priorityLiens : List Nat
  equalRankDebtOrOwnerWeights : Nat
  heldAtSale : Nat
  lien : Bool
  assignmentPredatesSubdivisionB : Bool
  earlierAssignmentRecognized : Bool
  titleHolderDeceased : Bool
  probate13100Affidavit : Bool
  asOf : Date
  litigation : SaleProceeds.Proceedings
  boardOrder : Bool
  delegatedOrder : Option CountyClaimOfficer
  deriving Repr, ToJson, FromJson
def claimAmount (p : SaleBalanceClaim) : Rat :=
  let remaining := (SaleProceeds.tiers (p.notice.excess-surplusCosts p.notice) p.priorityLiens).2
  let groupSize := p.equalRankDebtOrOwnerWeights
  let pool := if p.lien then min remaining groupSize else remaining
  (pool : Rat)*p.heldAtSale/groupSize
def saleBalanceRows (src : String) (p : SaleBalanceClaim) : Plan RegionalEffect :=
  let c := p.claim
  let post := SaleProceeds.filed c.sent
  let recorded := c.deedRecorded
  let cutoff := Procedure.months recorded 12
  let dates := withinProgram p.notice.sale p.asOf recorded && SaleProceeds.validProcess p.notice.sale p.asOf p.litigation
  let timely := dates && paidByDate p.asOf post && post.any (withinProgram p.notice.sale cutoff)
  let old := c.assigned && p.assignmentPredatesSubdivisionB
  let adjusted := if old then {c with
    datedExplicitPostSaleWriting := p.earlierAssignmentRecognized,
    mutualFullValueFactsDisclosed := p.earlierAssignmentRecognized} else c
  let proof := SaleProceeds.properClaimant adjusted && p.heldAtSale>0 && p.heldAtSale≤p.equalRankDebtOrOwnerWeights
  let decision := c.boardDecisionDay
  let decided := paidByDate p.asOf decision && decision.any fun d => paidByDate d post
  let start := SaleProceeds.payoutDate recorded p.litigation
  let canPay := timely && proof && decided && (p.boardOrder || p.delegatedOrder.any claimOfficer) &&
    paidByDate p.asOf start && surplusCosts p.notice ≤ p.notice.excess
  let amount := claimAmount p
  let noSuit := match p.litigation with | .refusedNoSuit _ => true | _ => false
  let court := match p.litigation with | .courtPending | .finalPermitsOrdinaryDistribution _ => true | _ => false
  ⟨src,[dueOn dates cutoff ++ measured (timely && proof) amount,
    parcelTest timely ++ seek (!dates || !post.any Date.valid) "Verify sale, deed, proceedings and compliant filing method.",
    regionalRow (c.assigned && !(adjusted.datedExplicitPostSaleWriting && adjusted.mutualFullValueFactsDisclosed))
      "Ineffective assignment." ++ regionalRow old "Earlier assignment tested under prior law.",
    regionalRow ((c.assigned || c.forOtherPerson) && !c.proofOfSourceAmountAndDirectFreeAlternative)
      "Attach proof of disclosure of source, amount and direct free filing option.",
    parcelTest c.adequateBoardProof,
    startsOn (dates && start.isSome) (start.getD cutoff) ++ regionalRow canPay "Ordered distribution.",
    measured (canPay && p.lien) amount,measured (canPay && !p.lien) amount,
    regionalRow (dates && (noSuit || start.isNone)) "Hold pending outcome or one year after denial without suit.",
    regionalRow court "Final order required. Honor any court-directed disposition.",
    regionalRow (!p.lien && p.titleHolderDeceased) "Heirs may support claim by Probate Code affidavit." ++
      parcelTest (!p.lien && p.titleHolderDeceased && p.probate13100Affidavit),
    dueOn decided (California.Statute.plusDays 90 (decision.getD p.asOf))]⟩
def publishedSurplus : SurplusNotice := ⟨⟨2025,9,2⟩,1010000,true,true,500,200,9300⟩
def recordedLienClaim : SaleBalanceClaim :=
  ⟨publishedSurplus,{SaleProceeds.postExample true with boardDecisionDay := some ⟨2026,9,11⟩},
    [700000],800000,500000,true,false,false,false,false,⟨2026,9,17⟩,.clear,true,none⟩
theorem equal_rank_shortfall :
    claimAmount recordedLienClaim = 187500 ∧
    surplusPublish {publishedSurplus with publicationCost := 1010000} = false := by decide +kernel
end TaxLaw.StateProcedureLaw
