import TaxLaw.UntimelyNotice
namespace TaxLaw.Disputes
open SourceReading Procedure Merchants Lean
inductive Candidate where
  | corporation | llc | qualifiedPartnership | trust | other
  deriving Repr,DecidableEq,ToJson,FromJson
structure Prior where
  category : Candidate
  predecessorOrEntityFiledOrUnderTaxInquiry : Bool
  voluntaryBeforeUnilateralContactCompleteSixYearsApprovedForm : Bool
  californiaOrganizedOrRegistered : Bool
  permanentStaffedFacilityOutsidePublicWarehouseException : Bool
  everMaterialTrustAdministrationInState : Bool
  deriving Repr,ToJson,FromJson
def admitted (x : Prior) :=
  x.category != .other && (x.category != .trust || !x.everMaterialTrustAdministrationInState) &&
   !x.predecessorOrEntityFiledOrUnderTaxInquiry && x.voluntaryBeforeUnilateralContactCompleteSixYearsApprovedForm &&
   !x.californiaOrganizedOrRegistered && !x.permanentStaffedFacilityOutsidePublicWarehouseException
def qualified : Article "CA:19192" := ⟨onFacts admitted⟩
structure ComplianceYear where
  taxImposed : Nat
  shownIncludingQualifiedAmendments : Nat
  goodFaithAccepted : Bool
  deriving Repr,ToJson,FromJson
def lowTax (s : ComplianceYear) :=
  s.taxImposed>0 && 10*(s.taxImposed-s.shownIncludingQualifiedAmendments) ≥ s.taxImposed && !s.goodFaithAccepted
def voidTerm (other19194EventFound : Bool) (yearsCovered : List ComplianceYear) :=
   other19194EventFound || yearsCovered.any lowTax
def nullification : Article "CA:19194" := ⟨onFacts (fun q : Bool × List ComplianceYear => voidTerm q.1 q.2)⟩
theorem admitted_good_faith (t : ComplianceYear) (ok : t.goodFaithAccepted) : lowTax t = false := by
  simp [lowTax,ok]
def audited : Article "CA:19193" :=
  ⟨direct (fun signed : Bool => signed) (fun _ => "FTB retains examination and assessment for covered years.")⟩
structure Agreement where
  candidateAtApplication : Prior
  signedWithApproval : Date
  maximumExtensionGranted : Bool
  longestExtendedDueAnyReliefYear : Date
  testedYearEnd : Date
  earlierTrustIncomeTaxableToBeneficiary17745 : Bool
  failuresOtherwiseEstablishedIncludingPaymentAfterAnyInstallments : Bool
  sixOrdinaryCalendarYearReturns : List ComplianceYear
  deriving Repr,ToJson,FromJson
structure Relief where
  agreementVoided : Bool
  genericFilingAndPaymentLimit : Date
  priorEntityYearAssessmentWaived : Bool
  specialTrustBeneficiaryIncomeTaxationStillPossible : Bool
  mayWaiveSpecifiedPenalties : Bool
  preSigningInstallmentEstimatedTaxAdditionExcluded : Bool
  canExamineCoveredYears : Bool
  deriving Repr,DecidableEq,ToJson
def terms (x : Agreement) : Relief :=
  let d := x.signedWithApproval
  let byDate := if x.maximumExtensionGranted then Remedy.laterDate (days 120 d) x.longestExtendedDueAnyReliefYear
                else days 30 d
  let voided := voidTerm x.failuresOtherwiseEstablishedIncludingPaymentAfterAnyInstallments x.sixOrdinaryCalendarYearReturns
  let older := decide (x.testedYearEnd.stamp<(Remedy.back d 72).stamp)
  ⟨voided,byDate,older && !voided,x.earlierTrustIncomeTaxableToBeneficiary17745,!older && !voided,!voided,true⟩
def agreement : Article "CA:19191" := ⟨direct (fun x : Agreement => admitted x.candidateAtApplication) terms⟩
def examineAgreement (x : Agreement) : Except String Relief := do
  if !admitted x.candidateAtApplication || !x.signedWithApproval.valid || x.signedWithApproval.year != 2026 ||
      !x.testedYearEnd.valid || x.testedYearEnd.year>2025 || x.testedYearEnd.stamp%10000 != 1231 ||
      !x.longestExtendedDueAnyReliefYear.valid || x.sixOrdinaryCalendarYearReturns.length != 6 ||
      (x.earlierTrustIncomeTaxableToBeneficiary17745 && x.candidateAtApplication.category != .trust) then
    throw "Use approved signed agreement with qualified entity and six ordinary full calendar years through 2025."
  return terms x
def taxCheck (old faith : Bool) (amount : Nat) : Agreement :=
  ⟨⟨.corporation,false,true,false,false,false⟩,⟨2026,4,15⟩,false,⟨2026,10,15⟩,
    ⟨if old then 2019 else 2025,12,31⟩,false,false,⟨100000,amount,faith⟩::List.replicate 5 ⟨500,500,true⟩⟩
end TaxLaw.Disputes
