import TaxLaw.AnnualUsePurchases
import TaxLaw.ClocksOnSalesNotices

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
structure UseDetermination where
  filing : UseOnIncome
  dueForLimit : Date
  spouseReportedIfSeparate : Option Nat
  claimedSmallItemDeficiency : Nat
  otherQualifiedDeficiency : Nat
  fraudOrAvoidance : Bool
  servedBy : Merchants.Service
  deriving Repr, ToJson, FromJson
def separateAssessment (d : UseDetermination) : Merchants.Elected :=
  let f := d.filing
  let small := if protectedSmallUse f then 0 else d.claimedSmallItemDeficiency
  ⟨hasUseElection f && timelyUseReturn f && useLedgerOK f && d.dueForLimit.valid &&
    d.dueForLimit.stamp ≤ f.dueIncludingApplicableExtensions.stamp,
   f.year.starts.year,f.year.starts,d.dueForLimit,f.filed,spouseElection f.year,d.spouseReportedIfSeparate,
   f.reportedAsQualified.getD 0,small + d.otherQualifiedDeficiency,d.fraudOrAvoidance⟩
def electedAssessmentRows (src : String) (d : UseDetermination) : Plan RegionalEffect :=
  let q := separateAssessment d
  let eligible := Merchants.qualifiesHere q
  let gross := Merchants.grossGap q
  let applies := eligible && q.deficiencyCents > 0 && !d.fraudOrAvoidance
  let notice := Merchants.served d.servedBy
  let test := fun (trigger : Bool) years =>
    let endAt := Merchants.electionLast q years
    let timely := notice.any (withinProgram q.filed endAt)
    dueOn trigger endAt ++ regionalRow (trigger && timely) "Service satisfies nominal window." ++
      regionalRow (trigger && !timely) "Service in nominal window unestablished."
  ⟨src,[test (applies && !gross) 3 ++
      seek (eligible && d.fraudOrAvoidance) "Fraud or avoidance exception. Check governing limit." ++
      regionalRow (protectedSmallUse d.filing) "Exclude protected small purchases from determination.",
    test (applies && gross) 6,
    regionalRow (eligible && gross) "Deficiency exceeds one quarter of reported qualified tax." ++
      regionalAmount eligible (Merchants.qualifiedBase q) ++ regionalAmount eligible q.deficiencyCents ++
      seek (q.separatelyMarried != q.spouseReportedCents.isSome) "Confirm reported amounts on both separate returns.",
    retailCriterion (timelyUseReturn d.filing && acceptableUse d.filing) ++
      seek (!eligible) "Check timely original election, period, due date and applicable notice limit.",
    retailCriterion (eligibleYear d.filing.year)]⟩
def separatedNotice (over : Nat) : UseDetermination :=
  ⟨halfUseReturn,⟨2026,4,15⟩,some 7200,0,3600+over,false,
    .personallyProperIncludingCorporateDesignee ⟨2030,1,1⟩⟩
theorem qualified_notice_includes_both_returns :
    Merchants.grossGap (separateAssessment (separatedNotice 0)) = false ∧
    Merchants.grossGap (separateAssessment (separatedNotice 1)) = true ∧
    Merchants.electionLast (separateAssessment (separatedNotice 1)) 6 = ⟨2032,4,15⟩ ∧
    acceptableUse {halfUseReturn with filed := ⟨2026,5,1⟩} = true ∧
    timelyUseReturn {halfUseReturn with filed := ⟨2026,5,1⟩} = false := by decide +kernel

def volunteerTime (x : Merchants.Volunteer) (ok : Bool) :=
  dueOn (x.q.valid && ok) (Merchants.shortTime x) ++
    seek (ok && !x.q.valid) "Verify liability quarter." ++
    regionalRow (x.q.valid && ok) "Deficiency notice must be served by this day despite §6487."
def volunteerSellerRows (src : String) (r : Merchants.Retail) : Plan RegionalEffect :=
  let x := r.first
  let yes := Merchants.fresh x && !x.here && r.registeredVoluntarily && r.engaged6203 && !r.fraud
  let found := Procedure.excused x.cause
  ⟨src,[volunteerTime x yes,retailCriterion (!x.here && !x.priorRegistration),retailCriterion r.engaged6203,
    retailCriterion r.registeredVoluntarily,retailCriterion (!x.previouslyContactedAsSpecified),
    retailCriterion (x.departmentFindsReasonableNotNegligentDisregardOrEvasion && !r.fraud),
    regionalRow (yes && found) "Penalty relief mandatory on this finding." ++
      regionalRow (Procedure.filingOutstanding x.cause) "File supporting facts under penalty of perjury."]⟩
structure VoluntaryBuyer where
  first : Merchants.Volunteer
  voluntarilyFiledIndividualUseReturn : Bool
  taxableUseHereOfPurchaseFromRetailerOutside : Bool
  priorIndividualUseReturn : Bool
  priorIncomeUseReport : Bool
  engagedHereAsRetailer6015 : Bool
  vehicleVesselOrAircraft6271 : Bool
  departmentFindsReasonableCauseForLateReportingOrRemitting : Bool
  departmentFindsCircumstancesBeyondControl : Bool
  deriving Repr, ToJson, FromJson
def volunteerBuyerRows (src : String) (r : VoluntaryBuyer) : Plan RegionalEffect :=
  let x := r.first
  let first := x.here && !x.priorRegistration && !r.priorIndividualUseReturn && !r.priorIncomeUseReport
  let voluntary := r.voluntarilyFiledIndividualUseReturn && r.taxableUseHereOfPurchaseFromRetailerOutside
  let yes := voluntary && first && Merchants.fresh x && !r.engagedHereAsRetailer6015 && !r.vehicleVesselOrAircraft6271
  let relief := r.departmentFindsReasonableCauseForLateReportingOrRemitting || r.departmentFindsCircumstancesBeyondControl
  ⟨src,[volunteerTime x yes,retailCriterion voluntary,retailCriterion first,retailCriterion (!x.priorRegistration),
    retailCriterion (!r.priorIndividualUseReturn),retailCriterion (!r.priorIncomeUseReport),
    retailCriterion (!r.engagedHereAsRetailer6015),retailCriterion (!x.previouslyContactedAsSpecified),
    retailCriterion x.departmentFindsReasonableNotNegligentDisregardOrEvasion,
    regionalRow (yes && relief) "Penalty relief discretionary on either finding." ++
      regionalRow (!r.vehicleVesselOrAircraft6271 && Procedure.filingOutstanding x.cause)
        "File signed supporting facts under penalty of perjury.",
    regionalRow r.vehicleVesselOrAircraft6271 "Vehicle, vessel or aircraft excluded."]⟩

structure MarketplaceOutreach where
  firstVoluntaryRegistration : Date
  returnsOrTaxBeforeContact : Bool
  completedReturnsAllReachablePeriodsBy : Date
  fullyPaid : Option Date
  appliedForPlan : Option Date
  finalPaymentUnderAgreement : Option Date
  facilitator6041ForDeliveryHere : Bool
  itStoredSellerInventoryHere : Bool
  otherNexus : Bool
  sale : Date
  deriving Repr, ToJson, FromJson
def outreachDue := California.Statute.plusDays 90 ⟨2019,6,27⟩
def firstMarketFacts (p : MarketplaceOutreach) : Merchants.Stored :=
  let r := p.firstVoluntaryRegistration
  let plan := p.appliedForPlan.bind fun a =>
    if paidByDate outreachDue (some a) then p.finalPaymentUnderAgreement.filter (withinProgram a ⟨2021,12,31⟩)
    else none
  ⟨!r.valid || r.stamp < 20181201,p.returnsOrTaxBeforeContact,
   paidByDate outreachDue (some r) && paidByDate outreachDue (some p.completedReturnsAllReachablePeriodsBy),
   paidByDate outreachDue p.fullyPaid,plan,p.facilitator6041ForDeliveryHere && p.itStoredSellerInventoryHere && !p.otherNexus,p.sale⟩
def marketOutreachRows (src : String) (p : MarketplaceOutreach) : Plan RegionalEffect :=
  let q := firstMarketFacts p
  let yes := Merchants.earlySeller q
  let check := q.sale.valid && yes
  ⟨src,[regionalRow (check && q.sale.stamp < 20160401) "Determination barred for this sale." ++
      regionalRow (check && q.sale.stamp ≥ 20160401) "Sale within reachable period." ++ seek (!q.sale.valid) "Check sale date.",
    retailCriterion yes,retailCriterion (!q.registeredBeforeDec2018),retailCriterion (!q.filingOrPaymentBeforeContact),
    dueOn true outreachDue ++ retailCriterion (q.voluntaryRegistrationAllReturnsWithin90DaysOfAct &&
      (q.timelyPaidInFull || q.appliesAndFinallyPaysUnderAgreement.isSome)) ++ dueOn p.appliedForPlan.isSome ⟨2021,12,31⟩,
    retailCriterion q.soleNexusFacilitationForDeliveryHereAndInventoryStoredHere,
    regionalRow (yes && withinProgram ⟨2016,4,1⟩ ⟨2019,3,31⟩ q.sale) "Penalty relief mandatory."]⟩
inductive OwnershipAction where
  | sale | incorporation | partnerAdditionOrRemoval | spouseInterestEndsBySeparationOrDivorce | other
  deriving DecidableEq, Repr, ToJson, FromJson
structure DepartingPartner where
  naturalPerson : Bool
  departmentShowsGeneralPartner : Bool
  withdrew : Bool
  formerOwnerAction : OwnershipAction
  createdNewPerson6005 : Bool
  notifiedDepartment : Bool
  fraudOrEvasion : Bool
  retainsSuccessorCorporateInterest : Bool
  change : Date
  noticeSection : Nat
  determinationPeriodStart : Date
  unpaidSelfAssessmentDue : Option Date
  deriving Repr, ToJson, FromJson
def withdrawalFacts (x : DepartingPartner) : Merchants.Former :=
  ⟨x.naturalPerson && x.departmentShowsGeneralPartner,
    x.withdrew && x.formerOwnerAction != .other && x.createdNewPerson6005 && !x.notifiedDepartment,
    x.fraudOrEvasion || x.retainsSuccessorCorporateInterest,x.change,
    if [6486,6515,6536].contains x.noticeSection && x.determinationPeriodStart.valid then some x.determinationPeriodStart else none,
    x.unpaidSelfAssessmentDue.filter (·.valid)⟩
def partnerWithdrawalRows (src : String) (p : DepartingPartner) : Plan RegionalEffect :=
  let x := withdrawalFacts p
  let yes := p.change.valid && x.recordedNaturalGeneralPartner && x.withdrewCreatingNewPersonWithoutNotification &&
    !x.fraudOrIntentOrRetainedSuccessorCorporateOwnership
  let w := Merchants.consequences x
  ⟨src,[dueOn (yes && w.1.isSome) (w.1.getD p.change) ++ seek (!p.change.valid || !p.determinationPeriodStart.valid) "Check dates.",
    startsOn yes (Procedure.months (Merchants.quarterDue p.change) 36) ++
      regionalRow (yes && w.2) "Former partner has no liability for this unpaid self-assessment.",
    regionalRow x.fraudOrIntentOrRetainedSuccessorCorporateOwnership "Exceptions bar both limitations.",
    retailCriterion p.fraudOrEvasion,retailCriterion p.retainsSuccessorCorporateInterest,
    retailCriterion (p.formerOwnerAction != .other && p.createdNewPerson6005),retailCriterion p.naturalPerson]⟩
def marketInstallment : MarketplaceOutreach :=
  ⟨⟨2019,8,1⟩,false,⟨2019,9,25⟩,none,some ⟨2019,9,25⟩,some ⟨2021,12,31⟩,true,true,false,⟨2019,3,31⟩⟩
def leftInMarch : DepartingPartner :=
  ⟨true,true,true,.partnerAdditionOrRemoval,true,false,false,false,⟨2021,3,31⟩,6486,⟨2021,4,1⟩,some ⟨2024,4,30⟩⟩
theorem outreach_and_departure_edges :
    outreachDue = ⟨2019,9,25⟩ ∧ Merchants.earlySeller (firstMarketFacts marketInstallment) = true ∧
    Merchants.earlySeller (firstMarketFacts {marketInstallment with finalPaymentUnderAgreement := some ⟨2022,1,1⟩}) = false ∧
    Merchants.consequences (withdrawalFacts leftInMarch) = (some ⟨2025,4,30⟩,true) := by decide +kernel
end TaxLaw.StateProcedureLaw
