import TaxLaw.CoverageFields
namespace TaxLaw.DataSharing
open SourceReading Procedure Merchants Lean
inductive Performance where
  | provided | notForConfidentiality | failedForOtherReason | notApplicable
  deriving DecidableEq, Repr, ToJson, FromJson
structure City where
  executedReciprocalTaxAgreementEachBearsCosts : Bool
  alternativeCostsAndYearOneReceiptIfApplicable : Bool
  officeAndResidentBusinessIncomeAddressOnFile : Bool
  onlyNameAddressTaxIDOrBusinessCode : Bool
  employeesOnlyEligibleUseAndSafeguardsInPlace : Bool
  hasBusinessLicenseOrTaxProgram : Bool
  annualDataRequestedByFTB : Bool
  boardPerformance : Performance
  suspectedOrActualIncidentDiscovered : Bool
  hoursToNotify : Option Nat
  timelyDetailedIncidentReport : Bool
  classificationAndProcedureIndependentlyConfirmed : Bool
  deriving Repr,ToJson,FromJson
def reciprocalScope (x : City) :=
 x.executedReciprocalTaxAgreementEachBearsCosts && x.officeAndResidentBusinessIncomeAddressOnFile &&
  x.onlyNameAddressTaxIDOrBusinessCode && x.employeesOnlyEligibleUseAndSafeguardsInPlace
def annualDuty (x : City) :=
 x.hasBusinessLicenseOrTaxProgram && x.annualDataRequestedByFTB &&
    !(x.executedReciprocalTaxAgreementEachBearsCosts && x.boardPerformance == .failedForOtherReason)
def costTest (x : City) := x.executedReciprocalTaxAgreementEachBearsCosts || x.alternativeCostsAndYearOneReceiptIfApplicable
theorem confidentiality_does_not_cancel (x : City) (h : x.boardPerformance = .notForConfidentiality) :
    annualDuty x = (x.hasBusinessLicenseOrTaxProgram && x.annualDataRequestedByFTB) := by
  simp [annualDuty,h]
theorem reciprocal_cost_sufficient (x : City) (h : reciprocalScope x) : costTest x = true := by
  simp only [reciprocalScope,Bool.and_eq_true] at h
  simp_all [costTest]
structure Duties where
  withinReciprocalRecipientFieldAndUseLimits : Bool
  meetsFurnishingCostRule : Bool
  ownCostsBothParties : Bool
  cityMustSupplyRestrictedAnnualData : Bool
  notifyIn24AndProvideDetailedReport : Bool
  timelyNoticeAndReportSatisfied : Option Bool
  deriving Repr,ToJson,DecidableEq
def localDuties (x : City) : Duties :=
 ⟨reciprocalScope x,costTest x,x.executedReciprocalTaxAgreementEachBearsCosts,annualDuty x,
  x.suspectedOrActualIncidentDiscovered,if !x.suspectedOrActualIncidentDiscovered then none else
    some (x.hoursToNotify.any (fun n => n≤24) && x.timelyDetailedIncidentReport)⟩
def offerCity : Article "CA:19551.1" := ⟨onFacts localDuties⟩
def annualCity : Article "CA:19551.5" := ⟨direct annualDuty (fun x =>
  (x.executedReciprocalTaxAgreementEachBearsCosts,
    ["business or sole owner","business mail","specified tax ID","industry code",
      "start","cessation","local account or license","ownership type"]))⟩
def affidavit : Article "CA:19551" :=
  ⟨direct (fun q : Bool × Bool × Bool => q.1 && !q.2.1)
    (fun (_politicalSubdivision,_exception195511,affectedRequestsAccess) =>
     ("Affidavit only. Copy to affected person when requested by official.",affectedRequestsAccess))⟩
def municipal (x : City) : Except String Duties := do
   if !x.classificationAndProcedureIndependentlyConfirmed ||
    (!x.executedReciprocalTaxAgreementEachBearsCosts && x.boardPerformance != .notApplicable) ||
    (!x.suspectedOrActualIncidentDiscovered && x.hoursToNotify.isSome) then
     throw "Verify 2025 agreement, city jurisdiction, protected fields, usage and safeguards. Do not include actual identifying data."
   return localDuties x
def agency (p : Performance) (hours : Option Nat := none) : City :=
 ⟨true,false,true,true,true,true,true,p,hours.isSome,hours,hours.isSome,true⟩
end TaxLaw.DataSharing
