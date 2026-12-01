import TaxLaw.ReviewFederalBasics
import TaxLaw.ReviewFederalOrdering
import TaxLaw.SurpriseBillAdjudication

namespace TaxLaw.ReviewFederal
open Lean ReviewEvidence CodeConstructionLaw
open California (Date)

open BusinessCreditsLaw (QPAGroup medianQPA)

structure QpaRulemaking where
  established : Date
  laborConsulted : Bool
  hhsConsulted : Bool
  naicConsulted : Bool
  accessInRuralUnderservedAndShortageAreasConsidered : Bool
  groupMarketsDistinguished : Bool
  nonFeePaymentsConsidered : Bool
  providerDisclosureAndComplaintProcessSpecified : Bool
  qualityOrFacilityAdjustmentInParticipatingRates : Bool
  deriving Repr, ToJson, FromJson

def qpaRuleBy : Date := ⟨2021,7,1⟩
def initialQpaSteps (x : QpaRulemaking) :=
  x.established.valid && x.established.stamp ≤ qpaRuleBy.stamp &&
  x.laborConsulted && x.hhsConsulted && x.naicConsulted &&
  x.accessInRuralUnderservedAndShortageAreasConsidered &&
  x.groupMarketsDistinguished && x.nonFeePaymentsConsidered &&
  x.providerDisclosureAndComplaintProcessSpecified

def qpaMandate : Rule :=
  rule (fun x : Option QpaRulemaking =>
    [give (.date qpaRuleBy),
     give (.duty "Treasury consults HHS and Labor and regulates market-specific QPA methodology, non-fee payments, provider disclosures, geographic regions and complaints"),
     give (.duty "Consult NAIC on regions, consider rural, underserved and shortage-area access and periodically update as appropriate using the No Surprises Act §109(a) findings")] ++
    withFact "Date, consultations and subjects of the initial rulemaking" x fun u =>
      [test "Enumerated initial rulemaking steps completed by deadline" (initialQpaSteps u),
       whenTrue u.qualityOrFacilityAdjustmentInParticipatingRates
         (.right "Methodology may reflect those quality or facility adjustments")])
    (some ⟨qpaRuleBy,true,true,true,true,true,true,true,false⟩)

theorem adjustment_discretion (x : QpaRulemaking) (a : Bool) :
    initialQpaSteps {x with qualityOrFacilityAdjustmentInParticipatingRates := a} = initialQpaSteps x ∧
    initialQpaSteps {x with nonFeePaymentsConsidered := false} = false := by
  simp [initialQpaSteps]

structure QpaArea where
  state : String
  censusDivision : String
  metropolitanArea : Option String
  deriving Repr, ToJson, FromJson, DecidableEq

inductive RegionalPooling where
  | local | statewide | division
  deriving Repr, DecidableEq

def pools (level : RegionalPooling) (a b : QpaArea) : Bool :=
  a.metropolitanArea.isSome == b.metropolitanArea.isSome &&
    match level with
    | .local => a.state == b.state && a.metropolitanArea == b.metropolitanArea
    | .statewide => a.state == b.state
    | .division => a.censusDivision == b.censusDivision

/-- Each entry is one independently countable January 31, 2019 contractual rate
    for the same base service, specialty and applicable facility category.
    Supply the underlying fee or derived equivalent for non-fee payments. -/
structure MarketRate where
  market : QPAGroup
  area : QpaArea
  cents : Nat
  deriving Repr, ToJson, FromJson

structure QpaRates where
  market : QPAGroup
  airAmbulanceBase : Bool
  serviceOrPickup : QpaArea
  comparableContractRates : List MarketRate
  deriving Repr, ToJson, FromJson

def marketRates (x : QpaRates) (r : RegionalPooling) :=
  (x.comparableContractRates.filter fun c =>
    c.market == x.market && pools r x.serviceOrPickup c.area).map (·.cents)

def firstPool (x : QpaRates) :=
  let broader := [RegionalPooling.statewide, .division]
  let levels := if x.airAmbulanceBase then broader else .local :: broader
  levels.find? fun r => (marketRates x r).length ≥ 3

def checkedMedian (baseYear : Nat) (rates : List Nat) : Option Nat := do
  let a := sortedByKey id rates
  let lo ← a[(a.length-1)/2]?
  let hi ← a[a.length/2]?
  BusinessCreditsLaw.indexedQpa baseYear lo hi

@[csimp]
theorem checked_median_eq : checkedMedian = medianQPA := by
  funext year rates
  simp only [checkedMedian, medianQPA, sorted_by_key_eq, mergeByKey, id_eq]

def ordinaryQpaTerms (x : QpaRates) : Findings :=
  match firstPool x with
  | none => [give (.missing "No sufficient 2019 pool. Supply database or first sufficient year facts under 26 CFR 54.9816-6T(c)")]
  | some r =>
    let rs := marketRates x r
    [test "Statewide pooling" (r == .statewide),
     test "Census division pooling" (r == .division),
     give (.units "2019 countable contracted rates" rs.length)] ++
    withFact "2025-indexed ordinary base QPA" (checkedMedian 2019 rs) fun cents => [give (.cents cents)]

def firstCity : QpaArea := ⟨"CA","Pacific",some "A"⟩
def secondCity : QpaArea := {firstCity with metropolitanArea := some "B"}
def pooledRates : QpaRates :=
  ⟨.large,false,firstCity,[⟨.large,firstCity,10000⟩,⟨.large,firstCity,15000⟩,
    ⟨.small,firstCity,25000⟩,⟨.large,secondCity,20000⟩]⟩

def ordinaryQpa : Rule :=
  rule (fun x : Option QpaRates =>
    [give (.duty "Distinguish large and small groups and establish regions considering rural, underserved and shortage-area access")] ++
    withFact "Market, area and comparable 2019 contractual base rates" x ordinaryQpaTerms)
    (some pooledRates)

theorem ordinary_qpa_example :
    ordinaryQpa.answer (some pooledRates) =
      [.enacted (.duty "Distinguish large and small groups and establish regions considering rural, underserved and shortage-area access"),
       .enacted (.finding "Statewide pooling" true),
       .enacted (.finding "Census division pooling" false),
       .enacted (.units "2019 countable contracted rates" 3), .enacted (.cents 18711)] :=
  by decide +kernel

theorem no_metro_rural_pool (r : RegionalPooling) (a b : QpaArea)
    (h : a.metropolitanArea.isSome ≠ b.metropolitanArea.isSome) : pools r a b = false := by
  simp [pools,h]

theorem third_rate_must_share_market :
    firstPool pooledRates = some .statewide ∧
    marketRates pooledRates .statewide = [10000,15000,20000] ∧
    firstPool {pooledRates with market := .small} = none := by decide +kernel

structure QpaDisclosure where
  qpaUsedForRecognizedAmountOrAirCostSharing : Bool
  downcoded : Bool
  detailsRequested : Bool
  databaseUsed : Bool
  newCodeUsedRelatedCode : Bool
  excludedIncentiveOrRetrospectiveAdjustment : Bool
  deriving Repr, ToJson, FromJson

def discloseQpa (x : QpaDisclosure) : Findings :=
  let used := x.qpaUsedForRecognizedAmountOrAirCostSharing
  let requested := used && x.detailsRequested
  [whenTrue used (.duty "With initial payment or denial, give the nonparticipant written QPA per service, certify applicability and computation, state the 30-business-day negotiation and general 4-business-day IDR option, and supply phone and email"),
   whenTrue (used && x.downcoded) (.duty "Disclose downcoding, reasons, service code or modifier changes and QPA without downcoding"),
   whenTrue requested (.duty "Timely disclose whether non-fee contracts contributed and whether an underlying fee or derived amount was used"),
   whenTrue (requested && x.databaseUsed) (.duty "Identify the eligible database"),
   whenTrue (requested && x.newCodeUsedRelatedCode) (.duty "Identify the related service code"),
   whenTrue (requested && x.excludedIncentiveOrRetrospectiveAdjustment)
     (.duty "Disclose the exclusion of incentive or retrospective amounts")]

def qpaDisclosure : Rule :=
  rule (fun x : Option QpaDisclosure =>
    [give (.duty "Prescribe information to share with nonparticipating providers and facilities")] ++
    withFact "QPA use, downcoding, provider request and methods used" x discloseQpa)
    (some ⟨true,true,true,false,false,false⟩)

theorem downcoding_without_request :
    ((discloseQpa ⟨true,true,false,true,false,false⟩).map judge)[1]? =
      some (.enacted (.duty "Disclose downcoding, reasons, service code or modifier changes and QPA without downcoding")) ∧
    ((discloseQpa ⟨true,true,false,true,false,false⟩).map judge)[3]? = some .unmet :=
  by decide +kernel

structure ComplaintReceipt where
  receivedByHHS : Date
  holidays : List Date
  oralOrWrittenReceiptNotice : Option Date
  explainedRightsObligationsAndNextSteps : Bool
  deriving Repr, ToJson, FromJson

def responseBy (q : ComplaintReceipt) (limit : Date) :=
  q.explainedRightsObligationsAndNextSteps &&
    q.oralOrWrittenReceiptNotice.any (fun n =>
      n.valid && q.receivedByHHS.stamp ≤ n.stamp && n.stamp ≤ limit.stamp)

def qpaComplaint : Rule :=
  rule (fun q : Option ComplaintReceipt =>
    [give (.duty "Provide a complaints process for §9816(a)(2)(A)(i)(I) and (II)"),
     give (.duty "HHS acknowledges receipt orally or in writing and explains rights, obligations and next steps within 60 business days")] ++
    withFact "HHS receipt date and observed holidays" (q.filter (fun x => x.receivedByHHS.valid)) fun x =>
    withFact "60th business day after receipt" (TraderRights.businessAfter x.receivedByHHS 60 x.holidays) fun limit =>
      [give (.date limit), test "Required response provided by deadline" (responseBy x limit)])
    (some ⟨⟨2025,3,3⟩,[⟨2025,5,26⟩],some ⟨2025,5,9⟩,true⟩)

theorem acknowledgment_needs_content (q : ComplaintReceipt) (d : Date) :
    responseBy {q with explainedRightsObligationsAndNextSteps := false} d = false ∧
    responseBy {q with oralOrWrittenReceiptNotice := none} d = false := by simp [responseBy]

structure AppointmentTimes where
  bookingMinutesAhead : Nat
  noticeMinutesAhead : Nat
  signedMinutesAhead : Nat
  noticeOnBookingDate : Bool
  noticeOnServiceDate : Bool
  deriving Repr, ToJson, FromJson

def advanceNotice (t : AppointmentTimes) :=
  t.bookingMinutesAhead ≥ t.noticeMinutesAhead && t.noticeMinutesAhead ≥ t.signedMinutesAhead &&
    t.signedMinutesAhead > 0 &&
    (if t.bookingMinutesAhead ≥ 4320 then t.noticeMinutesAhead ≥ 4320
     else t.noticeOnBookingDate) &&
    (!t.noticeOnServiceDate || t.noticeMinutesAhead ≥ 180)

structure ConsentRecord where
  times : AppointmentTimes
  separateNoticeAndConsentInHhsFormAndChosenMedium : Bool
  regionLanguagesOfferedAndInterpreterIfRequired : Bool
  disclosesNetworkStatusAndOptionalConsent : Bool
  listsNetworkAlternativesReferralAndCostSharing : Bool
  nonbindingGoodFaithEstimateAndPriorAuthorizationWarning : Bool
  voluntaryDatedSignatureByPatientOrAuthorizedRepresentative : Bool
  acknowledgesNoticeDateAndDeductibleRisk : Bool
  signedCopyProvided : Bool
  revokedInWritingBeforeService : Bool
  deriving Repr, ToJson, FromJson

def waiverRecord (r : ConsentRecord) :=
  advanceNotice r.times && r.separateNoticeAndConsentInHhsFormAndChosenMedium &&
    r.regionLanguagesOfferedAndInterpreterIfRequired &&
    r.disclosesNetworkStatusAndOptionalConsent && r.listsNetworkAlternativesReferralAndCostSharing &&
    r.nonbindingGoodFaithEstimateAndPriorAuthorizationWarning &&
    r.voluntaryDatedSignatureByPatientOrAuthorizedRepresentative &&
    r.acknowledgesNoticeDateAndDeductibleRisk && r.signedCopyProvided && !r.revokedInWritingBeforeService

structure IdRService where
  planYearBegan : Date
  nonparticipant : Bool
  airAmbulance : Bool
  coveredNonemergencyAtParticipatingFacility : Bool
  ancillaryOrNoNetworkAlternative : Bool
  unforeseenUrgentService : Bool
  waiverBarredByStateLaw : Bool
  consent : Option ConsentRecord
  deriving Repr, ToJson, FromJson

def noticeExclusion (x : IdRService) :=
  x.planYearBegan.valid && x.planYearBegan.year ≥ 2022 &&
    x.nonparticipant && !x.airAmbulance && x.coveredNonemergencyAtParticipatingFacility &&
    !x.ancillaryOrNoNetworkAlternative && !x.unforeseenUrgentService &&
    !x.waiverBarredByStateLaw && x.consent.any waiverRecord

def idrNoticeBar : Rule :=
  follow "Service, provider and applicable written notice and consent record"
    (fun x : IdRService =>
      [test "PHS Act §2799B-2(b) exemption for this service" (noticeExclusion x),
       whenTrue (noticeExclusion x) (.barred "This provider's §9817(b)(1)(B) notification"),
       whenTrue x.airAmbulance (.reference "42 USC 300gg-135")])
    ⟨⟨2025,1,1⟩,true,true,false,false,false,false,none⟩

theorem flight_cannot_waive (x : IdRService) :
    noticeExclusion {x with airAmbulance := true} = false ∧
    noticeExclusion {x with ancillaryOrNoNetworkAlternative := true} = false :=
  by simp [noticeExclusion]

theorem consent_timing_boundaries :
    advanceNotice ⟨4320,4319,12,true,false⟩ = false ∧
    advanceNotice ⟨4320,4320,12,true,false⟩ = true ∧
    advanceNotice ⟨300,179,12,true,true⟩ = false ∧
    advanceNotice ⟨300,180,12,true,true⟩ = true := by decide +kernel

end TaxLaw.ReviewFederal
