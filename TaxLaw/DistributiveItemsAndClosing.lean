import TaxLaw.CompanyBusinessTests
import TaxLaw.InterestsChangingDuringYear

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open FirmPartner MembersLaw

structure FirmItemAccount where
  item : MembersLaw.Item
  partnershipGross : Nat
  otherGross : Nat
  expense : FirmPartner.Cost
  expenseAmount : Nat
  choice : MembersLaw.Choice
  deriving Repr, ToJson, FromJson

def memberShares (x : FirmItemAccount) : List Finding :=
  let q := x.item
  let good := numbers q.share
  let share := fun (k : FirmPartner.Kind) =>
    balanceIf (good && q.classification == k) (allocated q.share q.value)
  [ratioIf good (portion q.share) 10000 ++ reviewIf (!good) "Verify partnership interest and agreement.",
   share .shortGain,share .longGain,share .gain1231,share .charity,share .dividend,share .foreignTax,
   share .separate,share .ordinary,
   instructionIf (good && q.classification != .ordinary) "Retain character determined as at direct source.",
   optionalAmount (grossForPartner (q.share,x.partnershipGross,x.otherGross)),
   instructionIf true "Apply partnership item procedures under §6221 and following."]

def entityExpenses (x : FirmItemAccount) : List Finding :=
  let denied := barredHere false x.expense
  let costPart := fun (k : FirmPartner.Cost) => amountIf (denied && k == x.expense) x.expenseAmount
  [instructionIf true "Compute as for an individual subject to specified exceptions.",
   instructionIf (x.item.classification != .ordinary) "State item separately.",
   amountIf denied x.expenseAmount,costPart .personal,costPart .foreign901,costPart .charity,costPart .operatingLoss172,
   costPart .individual211,costPart .oilGas611,
   instructionIf (!separateChoice x.choice) "Make election at partnership level.",
   instructionIf (x.choice == .cod108b5OrC3) "§108(b)(5) or (c)(3).",
   instructionIf (x.choice == .mining617) "Mining exploration.",
   instructionIf (x.choice == .foreign901) "Foreign and possession taxes.",
   instructionIf (separateChoice x.choice) "Each partner elects separately."]

structure CapitalSharing where
  share : Assignment
  asset : InsideLoss
  distribution : Mixing
  interest : InterestBasis
  gift : FamilySale
  deriving Repr, ToJson, FromJson

def contributionSharing (x : CapitalSharing) : List Finding :=
  let rule := instructionIf true
  let d := x.distribution
  let agrees := numbers x.share && x.share.agreedBP.isSome && x.share.substantialEconomicEffect
  let variation := markVariation x.asset
  let cross := distributedOK d && !d.sameOwner && before d.distributed d.transfer 7
  let r := deemedResult d
  let result := (r.getD (0,false)).1
  let loss := lossResult x.interest
  let gift := shareGiven x.gift
  [ratioIf agrees (portion x.share) 10000,
   ratioIf (numbers x.share && !agrees) x.share.interestBP 10000,
   instructionIf x.share.agreedBP.isNone "Allocation omitted.",
   instructionIf (!x.share.substantialEconomicEffect) "Allocation lacks substantial economic effect.",
   rule "Apply §704(c) regulations.",
   balanceIf true variation.1,
   instructionIf cross "Different distributee within seven years.",
   balanceIf r.isSome result ++ reviewIf r.isNone "Check transfer dates, replacement value and exact anniversary.",
   instructionIf (result != 0) "Character as sale to distributee.",
   balanceIf (result != 0) result ++ instructionIf (result != 0) "Adjust contributing partner and property bases.",
   instructionIf (variation.1 < 0) "Built-in loss at contribution.",
   amountIf true variation.2.1,
   amountIf (!x.asset.contributorOrSuccessor && variation.1 < 0) variation.2.2.1,
   amountIf true (-variation.1).toNat,
   rule "Replacement exception.",
   instructionIf cross "Distribution to another partner.",
   optionalDate d.qualifiedReplacement,
   countIf cross 180,
   dateIf cross d.dueWithExtension,
   amountIf (cross && replaceable d) d.qualifyingExemptAmount ++ instructionIf (cross && replaceable d) "Substitute property up to value replaced.",
   rule "Apply parallel rules to cash-basis payables and accrued unpaid items, including successors.",
   amountIf true loss.1,
   amountIf true loss.2.1,
   amountIf true x.interest.lossesIncludingLimitedCharityAndForeignTax,
   amountIf true x.interest.appreciationCharityExcess,
   optionalAmount (gift.map (·.2.1)) ++ instructionIf x.gift.absentForMilitaryService "Preserve share despite military absence. Exclude excessive capital share and compensation shifts.",
   amountIf (giftOfInterest x.gift) x.gift.valueOfInterest,
   rule "Apply §706(c)(2) upon transfer, liquidation or reduction."]

def basisUpdates705 (q : InterestBasis) : List Finding :=
  let m := amountIf true
  let y := lossResult q
  [m y.2.2,m (q.federalOrLocalTaxableGains+q.taxFree+q.depletionAboveBasis),
   m q.federalOrLocalTaxableGains,m q.taxFree,m q.depletionAboveBasis,
   m q.section733Reductions,m (y.1 - q.appreciationCharityExcess),m q.nondeductibleNoncapital,
   m q.cappedWellsDepletion,
   instructionIf true "If authorized by regulation use proportionate adjusted property basis on sale, exchange or liquidation."]

structure ChangingPartnership where
  period : MembersLaw.HoldingTest
  event : Reduction
  daily : DayInputs
  holding : Stake
  matchYear : Bool
  purposeApproved : Bool
  deriving Repr, ToJson, FromJson

def changingShares (x : ChangingPartnership) : List Finding :=
  let rule := instructionIf true
  let h := x.period
  let method := annualMethod h
  let regular := method.isSome && (retainYear h).isNone
  let majorityDay := testing h && h.aggregateOnEachTestingDayForProposedYear.all majority
  let ends := periodEnds x.event
  let d := x.daily
  let span := basePeriod d
  let a := apportionDay d
  let applies := canAllocate d && eachDay d
  [instructionIf (ends.any (·.2.2)) "Include §702 and §707(c) items for entity year ending within partner year.",
   countIf method.isSome (method.getD 0) ++ reviewIf method.isNone "Establish each testing day's interests.",
   rule "Apply year priority.",
   countIf (regular && majorityDay) h.proposedMajorityYear,
   countIf (regular && !majorityDay && h.commonPrincipalYear.isSome) (h.commonPrincipalYear.getD 0),
   countIf (regular && !majorityDay && h.commonPrincipalYear.isNone) (h.regulatoryFallback.getD 1231),
   countIf h.approvedOtherYearForNondeferralPurpose.isSome (h.approvedOtherYearForNondeferralPurpose.getD 0),
   instructionIf (principal x.holding && !x.matchYear && !x.purposeApproved) "Principal partner cannot change to different year without approved business purpose.",
   instructionIf (principal x.holding) "Five percent or more of profits or capital.",
   rule "Majority-interest year.",
   instructionIf majorityDay "Strict majority of both profits and capital on all testing days.",
   rule "Test as prescribed.",
   rule "First day of partnership year.",
   rule "Or representative days under regulations.",
   instructionIf (h.twoYearLock.isSome && !h.preventionRegulationsRequireChange) "No required further change for two succeeding years.",
   rule "Consider other required changes under §§441(i),584(i),644,1378(a).",
   optionalDate (ends.map (·.1)),
   optionalDate (ends.map (·.2.1)),
   instructionIf (!x.event.holderInterestEndsEntirely && !x.event.firmEndsUnder708) "Partial reduction leaves year open.",
   instructionIf d.changedInterestsInYear "Apply prescribed varying-interest method.",
   instructionIf (applies && d.cashMethodForItem) "Allocate specified cash item daily.",
   countIf applies a.assignedStamp,
   shareIf applies a.partnerNumerator 10000,
   rule "Cash-item classes.",
   instructionIf (d.kind == .interest) "Interest.",
   instructionIf (d.kind == .tax) "Tax.",
   instructionIf (d.kind == .serviceOrRent) "Services or property use.",
   instructionIf (d.kind == .prescribed) "Regulatory class.",
   rule "Clamp out-of-year periods.",
   dateIf (applies && d.attributableDay.stamp < span.first.stamp) span.first,
   dateIf (applies && d.attributableDay.stamp > span.last.stamp) span.last,
   instructionIf (applies && prior d) "Earlier-period deduction assigned first day.",
   ratioIf (applies && prior d) d.shareBPForAttributedPriorPeriod 10000,
   shareIf (applies && prior d) a.section755CapitalizedNumerator 10000 ++ instructionIf (applies && prior d && !d.stillAMemberOnFirstAssignedDay) "Capitalize departed partner share and allocate under §755.",
   rule "Tier test.",
   rule "Upper-tier changes.",
   instructionIf d.lowerTierPeriodIfThatEntityItem.isSome "Upper tier holds lower-tier interest.",
   shareIf (applies && d.lowerTierPeriodIfThatEntityItem.isSome) a.partnerNumerator 10000,
   rule "Ignore owner-specific closing when determining period."]

deriving instance Repr, ToJson, FromJson for FirmPartner.Mutual

structure NonpartnerTransfers where
  facts : Mutual
  servicesOrTransferDate : California.Date
  secretaryException : Bool := false
  oldRegulationApplies : Bool := false
  servicesOrContribution : Bool := false
  relatedAllocationThenDistribution : Bool := false
  outsideInSubstance : Bool := false
  directOrIndirectTransferIn : Bool := false
  relatedTransferOut : Bool := false
  saleInSubstance : Bool := false
  twoFirms : Bool := false
  laterBuyerGain : Nat := 0
  deriving Repr, ToJson, FromJson

/-- P.L. 119-21 §70602. Earlier federal treatment and California's earlier
    conformity date require a separate regulatory determination. -/
def transferRule707 (ca : Bool) (x : NonpartnerTransfers) :=
  if x.servicesOrTransferDate.stamp > 20250704 && !ca then !x.secretaryException
  else x.oldRegulationApplies

def disguisedShares (ca : Bool) (x : NonpartnerTransfers) :=
  let applies := transferRule707 ca x
  (applies && x.servicesOrContribution && x.relatedAllocationThenDistribution && x.outsideInSubstance,
   applies && x.directOrIndirectTransferIn && x.relatedTransferOut && x.saleInSubstance)

def transactionWithMember (ca : Bool) (x : NonpartnerTransfers) :=
  let t := disguisedShares ca x
  let y := x.facts
  bilateral {y with transferInSubstance := y.transferInSubstance || t.1 || t.2}

def businessWithPartner (x : NonpartnerTransfers) : List Finding :=
  let rule := instructionIf true
  let a := x.facts
  let modern := x.servicesOrTransferDate.stamp > 20250704
  let (fee,sale) := disguisedShares false x
  let controlled := connected a.equity && a.relatedTwoPartnershipsOrPartner
  let v := transactionWithMember false x
  let deferred := match v with | .postponeLoss n => some n | _ => none
  let ordinary := match v with | .ordinary n => some n | _ => none
  [instructionIf (!a.asPartner) "Treat transaction outside capacity as between partnership and nonpartner.",
   instructionIf modern "Services performed or property transferred after July 4, 2025. Apply except as Treasury provides." ++ instructionIf (!modern) "Earlier regulatory rule with no inference from amendment.",
   rule "Test disguised compensation.",
   instructionIf x.servicesOrContribution "Partner performs services or transfers property.",
   instructionIf x.relatedAllocationThenDistribution "Related direct or indirect allocation and distribution.",
   instructionIf x.outsideInSubstance "Outside partner capacity considered together.",
   instructionIf fee "Treat allocation and distribution under paragraph (1).",
   rule "Test disguised sale.",
   instructionIf x.directOrIndirectTransferIn "Partner transfers money or property.",
   instructionIf x.relatedTransferOut "Related transfer to same or another partner.",
   instructionIf x.saleInSubstance "Viewed together as sale or exchange.",
   instructionIf sale "Treat as nonpartner or between partners outside capacity.",
   optionalAmount deferred,
   instructionIf (controlled && !x.twoFirms) "Partner controls more than half of profits or capital.",
   instructionIf (controlled && x.twoFirms) "Same persons control both partnerships.",
   amountIf deferred.isSome (min (deferred.getD 0) x.laterBuyerGain) ++ instructionIf (controlled && x.twoFirms) "Coordinate §§267(d) and 267(a)(2).",
   instructionIf a.assetOtherThanCapitalForBuyer "Noncapital in transferee hands.",
   instructionIf (controlled && !x.twoFirms) "Partner-to-firm control.",
   instructionIf (controlled && x.twoFirms) "Common control.",
   optionalAmount ordinary,
   rule "Attribute under §267(c) other than paragraph (3).",
   balanceIf a.guaranteedServicesOrCapital a.realized ++ instructionIf a.guaranteedServicesOrCapital "Outside treatment only under §§61(a),162(a) subject to §263."]

def organizationalItems (x : InitialCost) : List Finding :=
  let s := x.qualifyingFacts
  let ok := (formation x).isSome
  let r := costWriteoff x
  [instructionIf (!Improvement.creation s) "Deny organizational election for syndication or ineligible costs.",
   instructionIf s.timelyElected "Partnership election.",
   amountIf ok r.deductionInOpeningYear,amountIf ok s.cost,amountIf ok (5000-(s.cost-50000)),
   amountIf ok r.ratableCumulative ++ instructionIf ok "Ratable over 180 months from opening.",
   amountIf (ok && x.liquidated) r.earlyLiquidationLoss,
   instructionIf (Improvement.creation s) "Organizational expense.",
   instructionIf s.incidentToCreation "Incident to creation.",
   instructionIf s.chargeableToCapital "Capitalizable.",
   instructionIf s.amortizableIfLimitedLife "Amortizable if life limited."]

structure VentureAndMember where
  firm : FirmPartner.Venture
  change : AgreementChange
  endFacts : Ends
  firstInterestBP : Nat
  item : Int
  deriving Repr, ToJson, FromJson

def ventureDefinitions (x : VentureAndMember) : List Finding :=
  let rule := instructionIf true
  let s := x.firm
  let divide := classified s == .divideAsSoleProprietors
  let o := ownerTerms x.endFacts
  let p := bothSchedules (s,x.firstInterestBP,x.item)
  [instructionIf (classified s == .partnership) "Unincorporated partnership carrying on business, venture or financial operation.",
   instructionIf (s.purpose == .passiveInvestment && !s.activeTrade) "Investment only.",
   instructionIf (s.purpose == .productionNoSale) "Joint production, extraction or use without selling.",
   instructionIf (s.purpose == .temporaryDealerGroup) "Short-period securities underwriting or distribution.",
   instructionIf (classified s == .permittedExclusionWithinAuthorizedScope) "Exclude to authorized extent after unanimous election and separate computability.",
   instructionIf o.1 "Member partner. Gift disregarded for material capital interest.",
   instructionIf (modified x.change == some true) "Adopted by unextended filing deadline.",
   instructionIf o.2.2.1 "Entire interest terminated by distribution or series.",
   rule "Test exchange status absent regulatory override.",
   rule "Continuation under §708.",
   rule "Adjustment under §743.",
   rule "Additional designated provisions.",
   instructionIf o.2.2.2 "Treat as exchange.",
   instructionIf divide "Joint return spouses.",
   instructionIf divide "Venture excluded from partnership treatment.",
   balanceIf p.isSome (p.getD (0,0)).1 ++ balanceIf p.isSome (p.getD (0,0)).2,
   instructionIf divide "Report divided items as individual sole proprietors.",
   rule "Qualified venture.",
   instructionIf s.twoSpousesOnlyAndEligibleForm "Only spouses are members.",
   rule "Both separately participate materially without §469(h)(5).",
   rule "Both elect.",
   rule "See §§704(b),706(c)(2) on interest changes."]

def allocatedLoss702 : FirmItemAccount := ⟨oneItem false,230000,44000,.foreign901,7000,.foreign901⟩
def mismatchedContributions (day : Nat) : CapitalSharing :=
  ⟨assigned true,⟨18000,9800,true,none,false⟩,replacementCase day,contributionBasis,
   ⟨some .ancestor,false,26000,5000,700,200,false⟩⟩
def memberDeparts : ChangingPartnership :=
  ⟨majorityYear 5100,endEarly true,oldDay false,⟨100,500⟩,false,false⟩
def disguisedServiceFee (day : Nat) : NonpartnerTransfers :=
  { facts := ⟨⟨1500,1300⟩,true,true,false,false,false,false,28000⟩, servicesOrTransferDate := ⟨2025,7,day⟩,
    servicesOrContribution := true, relatedAllocationThenDistribution := true, outsideInSubstance := true }
def coupleOperatesBusiness : VentureAndMember :=
  ⟨jointVenture,⟨⟨2026,2,10⟩,⟨2026,3,16⟩,true,false⟩,
   ⟨true,false,false,false,false,false,743,false,false⟩,3500,24500⟩

theorem july_services_follow_separate_disguised_payment_versions :
    transactionWithMember false (disguisedServiceFee 4) = .retainPartnership ∧
    transactionWithMember false (disguisedServiceFee 5) = .nonpartnerTreatment ∧
    transactionWithMember true (disguisedServiceFee 5) = .retainPartnership := by decide +kernel

theorem property_cross_distribution_day_180_allows_partial_replacement :
    precontribution (replacementCase 180) = -4600 ∧ precontribution (replacementCase 181) = -8200 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
