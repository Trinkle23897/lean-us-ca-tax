import TaxLaw.FireAndAnnexationRevenue

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California (Date)
open California.Statute (plusDays)

inductive BoundaryMeasure where
  | cityIncorporation | cityDisincorporation | newDistrict2215 | annexUnincorporated
  | otherLocal | countyLibrary19116 | schoolOnly | collegeFirstService
  deriving Repr, ToJson, FromJson, DecidableEq

structure ResolvingAnnexation where
  analysisStarted : Option Date := none
  mediationStarted : Option Date := none
  arbitrationStarted : Option Date := none
  cityAndCountyExtend : Bool := false
  allPeriodsAndSelectionComply : Bool := false
  cityAndCountyApproveOn : Option Date := none
  recommendationRejected : Bool := false
  deriving Repr, ToJson, FromJson

structure HistoricBoundary where
  filedUnder54900 : Bool := false
  filedWithEqualization : Bool := false
  incorporationVoteJune1979 : Bool := false
  finalStaffProjection : Option Nat := none
  county1977 : Nat := 0
  county1978 : Nat := 0
  deriving Repr, ToJson, FromJson

-- Multipliers in basis points, including the unchanged 100 percent.
structure TuitionAdjustment where
  population : Nat
  livingCosts : Nat
  personalIncomePerPerson : Nat
  deriving Repr, ToJson, FromJson

structure EducationExchange where
  withinSingleCounty : Bool := true
  jurisdictionsResolved : Bool := false
  requiredBoardResolved : Bool := false
  tuitionTaxesBeforeAnnexation : Nat := 0
  annualAdjustments : List TuitionAdjustment := []
  timberAndForestReceipts : Nat := 0
  deriving Repr, ToJson, FromJson

def tuitionTaxCeiling (s : EducationExchange) : Nat × Nat :=
  let adjusted := s.annualAdjustments.foldl (fun acc f =>
    acc*f.population * min f.livingCosts f.personalIncomePerPerson) s.tuitionTaxesBeforeAnnexation
  let scale := 100000000^s.annualAdjustments.length
  (adjusted-scale*s.timberAndForestReceipts,scale)

structure JurisdictionResolution where
  measure : BoundaryMeasure
  exchange : AreaRevenueTransfer
  application : Date
  noticeOfFiling : Date
  estimatesSent : Date
  estimatesReceived : Date
  asOf : Date
  effective : Option Date
  recordingCompletion : Option Date
  auditorNotified : Bool
  commissionReview : Bool
  extendedInWritingToAll : Bool
  incrementSpecified : Bool
  allCityCountyResolutions : Option Date
  renegotiationGrantedOnModification : Option Date
  revisedResolutions : Option Date
  masterDeterminesExchange : Bool
  district : Option NewDistrictService
  supervisorsConsultedAndRepresentedDistrict : Bool
  conflict : ResolvingAnnexation
  historic : HistoricBoundary
  school : EducationExchange
  postEffectiveAdjustmentApprovedByAll : Bool
  deriving Repr, ToJson, FromJson

def filedAnnexationInPeriod (d : Date) :=
  d.valid && d.stamp >= 19980101 && d.stamp <= 20280101

def ordinaryAnnexDeadline (s : JurisdictionResolution) :=
  plusDays (if s.extendedInWritingToAll then 90 else 60) s.estimatesReceived

def agreedInPeriod (start finish asOf : Date) (agreed : Option Date) :=
  agreed.any (fun d => d.valid && start.stamp <= d.stamp && d.stamp <= finish.stamp && d.stamp <= asOf.stamp)

def contestedAnnexation (s : JurisdictionResolution) :=
  s.commissionReview && s.measure == .annexUnincorporated && filedAnnexationInPeriod s.application &&
    s.asOf.stamp > (ordinaryAnnexDeadline s).stamp && !s.masterDeterminesExchange &&
    !agreedInPeriod s.estimatesReceived (ordinaryAnnexDeadline s) s.asOf s.allCityCountyResolutions

def timelyDistrictApproval (s : JurisdictionResolution) :=
  let process := s.conflict
  let special := contestedAnnexation s && process.allPeriodsAndSelectionComply &&
    agreedInPeriod s.estimatesReceived
      (if process.cityAndCountyExtend then s.asOf else plusDays 150 s.estimatesSent)
      s.asOf process.cityAndCountyApproveOn
  let initial := agreedInPeriod s.estimatesReceived (ordinaryAnnexDeadline s) s.asOf s.allCityCountyResolutions
  let amended := s.renegotiationGrantedOnModification.all (fun d =>
    d.valid && agreedInPeriod d (plusDays 30 d) s.asOf s.revisedResolutions)
  let district := s.district.all (fun x =>
    (!x.firstDistrictServiceInArea || newDistrictConditions x s.exchange) &&
    (!s.commissionReview || (x.firstDistrictServiceInArea && x.negotiatesItself) ||
      s.supervisorsConsultedAndRepresentedDistrict))
  let dates := [s.application,s.noticeOfFiling,s.estimatesSent,s.estimatesReceived,s.asOf].all Date.valid &&
    s.application.stamp <= s.noticeOfFiling.stamp && s.noticeOfFiling.stamp <= s.estimatesSent.stamp &&
    s.estimatesSent.stamp <= s.estimatesReceived.stamp && s.estimatesReceived.stamp <= s.asOf.stamp
  dates && (initial || special) && amended && district && s.incrementSpecified

def stageDeadline (required extended : Bool) (start : Option Date) :=
  optionalDate (if required && !extended then start.map (plusDays 30) else none)

def boundaryProceedings (s : JurisdictionResolution) : List Finding :=
  let kind := s.measure
  let city := kind == .cityIncorporation || kind == .cityDisincorporation
  let district := kind == .newDistrict2215
  let ordinary := kind == .otherLocal || kind == .annexUnincorporated
  let procedure := ordinary && s.commissionReview
  let school := kind == .schoolOnly || kind == .collegeFirstService
  let effective := s.effective.any (fun d => d.valid && d.stamp <= s.asOf.stamp)
  let implement := effective && s.auditorNotified
  let due := ordinaryAnnexDeadline s
  let canIssue := timelyDistrictApproval s
  let firstPeriod := agreedInPeriod s.estimatesReceived due s.asOf s.allCityCountyResolutions
  let inAnnex := procedure && kind == .annexUnincorporated && filedAnnexationInPeriod s.application
  let dispute := contestedAnnexation s
  let c := s.conflict
  let old := s.historic
  let early := s.application.stamp > 19780101 && s.application.stamp <= 19790101
  let incorporation := kind == .cityIncorporation
  let earlyCity := incorporation && ((early && old.filedUnder54900) || old.incorporationVoteJune1979)
  let projected := earlyCity && old.finalStaffProjection.isSome
  let education := s.school
  let notifiedBoard := education.requiredBoardResolved || education.jurisdictionsResolved
  let college := kind == .collegeFirstService
  let ceiling := tuitionTaxCeiling education
  let q := s.exchange
  let proposed := ((q.baseTransfer : Int)*1000000 + q.annualIncrement*q.growthTransferPPM).toNat
  let capped := !college || proposed*ceiling.2 <= 1000000*ceiling.1
  let ended := s.renegotiationGrantedOnModification.any (fun d =>
    s.asOf.stamp > (plusDays 30 d).stamp && !agreedInPeriod d (plusDays 30 d) s.asOf s.revisedResolutions)
  [instructionIf true "Adjust applicable prior allocations or annual tax increment for affected service territories.",
   transferPositions (ordinary && implement && canIssue) s.exchange,
   instructionIf city "Assign amounts under Government Code 56810 and 56815. Adjust section 96 or 96.1 balances under 56810 or 56813." ++ transferPositions (city && implement && !earlyCity) s.exchange,
   instructionIf district "Assign district and adjust agency balances under Government Code 56810. Use 56813 on dissolution." ++ transferPositions (district && implement && !early) s.exchange,
   instructionIf procedure "Before filing certificate notify all affected county assessors and auditors and identify affected local agencies.",
   dateIf ordinary (plusDays 30 s.noticeOfFiling) ++ instructionIf ordinary "Assessor supplies taxable territory values and tax-rate areas.",
   instructionIf ordinary "Auditor estimates affected territory revenue for the current fiscal year.",
   instructionIf ordinary "Determine each agency's section 96.1 and 96.5 proportions.",
   dateIf procedure (plusDays 45 s.noticeOfFiling) ++ instructionIf procedure "Notify affected agency boards of amount and factors." ++ reviewIf (procedure && s.estimatesSent.stamp > (plusDays 45 s.noticeOfFiling).stamp) "Auditor notice after statutory deadline.",
   dateIf ordinary due ++ instructionIf ordinary "Negotiate from receipt. Written extension notice to all agencies, auditor and commission changes deadline from 60 to 90 days.",
   instructionIf ordinary "Exchange may cover only increment. Specify future increment treatment in final resolution.",
   instructionIf (procedure && s.district.isSome) "Except under section 99.01 county supervisors represent district after consultation, notice to members and executive officer and opportunity to comment.",
   instructionIf (procedure && !canIssue) "Withhold filing certificate pending timely resolutions of every city and county." ++ instructionIf (procedure && canIssue) "Revenue exchange prerequisite satisfied.",
   optionalDate (s.renegotiationGrantedOnModification.map (plusDays 30)) ++ instructionIf (procedure && ended) "Modified-proposal proceedings terminate automatically for failure to present renewed resolutions within granted 30 days.",
   instructionIf dispute "Resolve qualified city-county annexation exchange through subdivision (e).",
   instructionIf (inAnnex && firstPeriod) "Timely negotiated resolution displaces fallback.",
   instructionIf (inAnnex && s.masterDeterminesExchange) "Master agreement displaces fallback.",
   instructionIf inAnnex "Inclusive January 1, 1998 to January 1, 2028 application window.",
   optionalDate s.recordingCompletion ++ instructionIf procedure "Notify auditor of exchange by recordation of completion certificate and adjust allocations.",
   instructionIf (ordinary && !procedure) "Notify BOE, assessors and auditors. Obtain estimates and unanimous city and county resolutions before effectiveness. Specify future increment and notify auditor." ++ instructionIf (kind == .countyLibrary19116) "Apply Education Code 19116 outside subdivision (c).",
   instructionIf ordinary "County and local agencies may adopt and revise master transfer agreement.",
   instructionIf dispute "Jointly select independent participants and divide their fees equally.",
   stageDeadline dispute c.cityAndCountyExtend c.analysisStarted ++ instructionIf dispute "Analyze all revenues, services, land use, city plans and costs within 30 days.",
   stageDeadline dispute c.cityAndCountyExtend c.mediationStarted ++ instructionIf dispute "If analysis yields no agreement undertake mediation up to 30 days.",
   stageDeadline dispute c.cityAndCountyExtend c.arbitrationStarted ++ instructionIf dispute "If unresolved conduct advisory arbitration up to 30 days. Recommend one last best offer." ++ instructionIf (dispute && c.recommendationRejected) "Reject only at public hearing with written findings.",
   dateIf (dispute && !c.cityAndCountyExtend) (plusDays 150 s.estimatesSent) ++ instructionIf dispute "Mutual extensions permitted. Commission fiscal conditions limited to those needed to implement exchange.",
   instructionIf (early && old.filedWithEqualization && !earlyCity) "For 1979 onward resolve exchanged amounts and notify auditor.",
   shareIf projected (2*(old.finalStaffProjection.getD 0)*old.county1978) (3*old.county1977) ++ instructionIf (earlyCity && !projected) "Commission determines transfer by October 10 under Government Code 54790.3.",
   instructionIf (incorporation && old.incorporationVoteJune1979) "Apply historical rule to 1980 and subsequent allocations.",
   instructionIf (district && early && s.application.stamp < 19790101 && old.filedUnder54900) "Apply Government Code 54790.3 from 1979.",
   instructionIf school "Outside subdivision (a), adjust school, community college or superintendent base or increment.",
   instructionIf school "Auditor estimates for parties and county board of education. Affected jurisdictions must resolve exchange.",
   optionalDate (if school then s.effective.map (plusDays 60) else none) ++ instructionIf (school && !education.jurisdictionsResolved && education.withinSingleCounty) "After 60 days without agreement county board of education resolves." ++ instructionIf (school && !education.jurisdictionsResolved && !education.withinSingleCounty) "State Board of Education resolves within 60 days of effective date.",
   transferPositions (school && implement && notifiedBoard && capped) s.exchange ++ instructionIf (school && notifiedBoard) "Notify auditor upon resolution.",
   shareIf college ceiling.1 ceiling.2 ++ instructionIf college "Negotiate the previously unserved area. Adjust tuition taxes annually for population and lower cost or per-capita income growth and subtract timber and forest receipts." ++ instructionIf (!capped) "Exchange exceeds ceiling.",
   instructionIf (effective && s.postEffectiveAdjustmentApprovedByAll) "Renegotiated agreement allowed for current and future fiscal years upon approval by all affected parties."]

def annexResolution (extend : Bool) : JurisdictionResolution :=
  ⟨.annexUnincorporated,agencyMove 0,⟨2025,1,2⟩,⟨2025,1,3⟩,⟨2025,1,28⟩,⟨2025,2,1⟩,
    ⟨2025,6,15⟩,some ⟨2025,6,2⟩,some ⟨2025,6,2⟩,true,true,extend,true,some ⟨2025,4,20⟩,
    none,none,false,some districtParticipation,false,{},{},{},false⟩

theorem annexation_window_last_date :
    filedAnnexationInPeriod ⟨2028,1,1⟩ = true ∧
    filedAnnexationInPeriod ⟨2028,1,2⟩ = false := by decide +kernel

theorem written_extension_prevents_mandatory_dispute_resolution :
    contestedAnnexation (annexResolution false) = true ∧
    contestedAnnexation (annexResolution true) = false := by decide +kernel

theorem college_exchange_takes_lower_growth :
    tuitionTaxCeiling {tuitionTaxesBeforeAnnexation := 100000, timberAndForestReceipts := 5000,
                       annualAdjustments := [⟨10200,11000,10500⟩]} = (10210000000000,100000000) := by decide +kernel
end TaxLaw.CorporateEarningsLaw
