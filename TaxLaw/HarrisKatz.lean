import TaxLaw.RemissionSurcharge
namespace TaxLaw.TraderRights
open SourceReading Procedure Merchants
def rightsName : Article "CA:7080" :=
  ⟨onFacts (fun _ : Unit => "Harris-Katz California Taxpayers' Bill of Rights")⟩
def purpose : Article "CA:7081" :=
  ⟨direct (fun relevantBetweenBoardAndTaxpayer : Bool => relevantBetweenBoardAndTaxpayer)
    (fun _ => "Seek correct liability. Intent to allow inquiry and every opportunity for taxpayer to present relevant evidence.")⟩
structure Stay where
  irreparableLossSufferedOrImminent : Bool
  pendingStayDaysDuringLimitation : Nat
  expiryDayBefore : Nat
  penaltiesAndInterestOtherwise : Nat
def stayed (q : Stay) :=
  (q.irreparableLossSufferedOrImminent,q.expiryDayBefore+q.pendingStayDaysDuringLimitation,q.penaltiesAndInterestOtherwise)
def rightsOffice : Article "CA:7083" := ⟨onFacts stayed⟩
theorem stay_preserves_additions (s : Stay) :
    (stayed s).2.2 = s.penaltiesAndInterestOtherwise ∧ s.expiryDayBefore ≤ (stayed s).2.1 := by
  simp [stayed]
structure Education where
  newlyRegistered : Bool
  groupInReport : Bool
  auditOrCompliance : Bool
  electronicBoardMemberOrControllerIdentified : Bool
def program : Article "CA:7084" :=
  ⟨onFacts (fun x : Education => (x.newlyRegistered || x.groupInReport || x.auditOrCompliance,
    x.newlyRegistered, x.auditOrCompliance, x.electronicBoardMemberOrControllerIdentified,
    "At least these groups. Simple contact, written introduction, seminars, materials, continuing education. Media restriction."))⟩
def annualFindings : Article "CA:7085" :=
  ⟨onFacts (fun sampleFields : List String =>
    (["provision","tax","industry","years","professional help","returns filed"].all sampleFields.contains,
     "Annual sample analysis, full board proposals hearing, report with legislative, regulatory, training and education recommendations."))⟩
def simple : Article "CA:7086" :=
  ⟨onFacts (fun annualBulletinOrAppropriateSubstantiveNotice : Bool =>
    ("Publish plain concise comprehensive statement of process, remedies, rights and duties",
     annualBulletinOrAppropriateSubstantiveNotice))⟩
inductive Evaluation where
  | individualByRevenue | accountsReceivableGoal | otherRevenueGoal | timeEfficiencyOrProductivity
  deriving DecidableEq
def barred (x : Evaluation) := x == .individualByRevenue || x == .otherRevenueGoal
def noQuota : Article "CA:7087" := ⟨onFacts (fun x => (barred x,"Certify compliance annually"))⟩
def serviceProgram : Article "CA:7088" :=
  ⟨onFacts (fun coordinatedWithAdvocate_annualReport_evaluatesTaxpayerContact : Bool × Bool × Bool =>
    coordinatedWithAdvocate_annualReport_evaluatesTaxpayerContact.1 &&
    coordinatedWithAdvocate_annualReport_evaluatesTaxpayerContact.2.1 &&
    coordinatedWithAdvocate_annualReport_evaluatesTaxpayerContact.2.2)⟩
def delayPlan : Article "CA:7089" :=
  ⟨onFacts (fun elapsedAndStandard : Nat × Nat =>
    ("Develop cooperative plan by July 1 1989 for timely petitions and refund claims. Special review if longer.",
    decide (elapsedAndStandard.1 > elapsedAndStandard.2)))⟩
structure Hearing where
  convenientBoardOfficeReasonableTime : Bool
  informedBeforeOfRightToAdvisor : Bool
  recorded : Bool
  priorNoticeOfRecording : Bool
  taxpayerEntitledToCopy : Bool
def protest : Article "CA:7090" :=
  ⟨onFacts (fun x : Hearing => x.convenientBoardOfficeReasonableTime && x.informedBeforeOfRightToAdvisor &&
    (!x.recorded || x.priorNoticeOfRecording && x.taxpayerEntitledToCopy))⟩
structure Conduct where
  knowingOfficialNontaxInquiryOrSurveillance : Bool
  otherwiseLawfulOrganizedCrimeInquiry : Bool
  multipleViolationInformationExchangeIncludingTax : Bool
def discipline : Article "CA:7092" :=
  ⟨direct (fun x : Conduct => x.knowingOfficialNontaxInquiryOrSurveillance &&
      !x.otherwiseLawfulOrganizedCrimeInquiry && !x.multipleViolationInformationExchangeIncludingTax)
    (fun _ => "Prohibited. Civil Service Act discipline including dismissal.")⟩
end TaxLaw.TraderRights
