import TaxLaw.ExciseFilingAuthority
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive ExcisePartnershipQuestion where
  | ca30353 (facts : PartnershipAgreement)
  | ca32388 (facts : PartnershipAgreement)
  | ca40166 (facts : PartnershipAgreement)
  | ca41127x5 (facts : PartnershipAgreement)
  | ca43447 (facts : PartnershipAgreement)
  | ca45608 (facts : PartnershipAgreement)
  | ca46463 (facts : PartnershipAgreement)
  | ca50138x5 (facts : PartnershipAgreement)
  | ca55208 (facts : PartnershipAgreement)
  | ca60492 (facts : PartnershipAgreement)
  | ca7983 (facts : PartnershipAgreement)
  | ca9032 (facts : PartnershipAgreement)
  | ca38576 (facts : PartnershipAgreement)
  deriving Repr, ToJson, FromJson

def excisePartnershipPlan : ExcisePartnershipQuestion → Plan Effect
  | .ca30353 x => partnershipRows "30353" false x
  | .ca32388 x => partnershipRows "32388" false x
  | .ca40166 x => partnershipRows "40166" false x
  | .ca41127x5 x => partnershipRows "41127.5" false x
  | .ca43447 x => partnershipRows "43447" false x
  | .ca45608 x => partnershipRows "45608" false x
  | .ca46463 x => partnershipRows "46463" false x
  | .ca50138x5 x => partnershipRows "50138.5" false x
  | .ca55208 x => partnershipRows "55208" false x
  | .ca60492 x => partnershipRows "60492" false x
  | .ca7983 x => partnershipRows "7983" false x
  | .ca9032 x => partnershipRows "9032" false x
  | .ca38576 x => partnershipRows "38576" true x

abbrev excisePartnershipRule := readPlan excisePartnershipPlan
theorem excisePartnership_cases (key : String) (x : ExcisePartnershipQuestion) (v : Judgments Effect) :
    resolve (excisePartnershipRule key) x = some v ↔ permits (excisePartnershipRule key) x v :=
  prescribed_effect _ _ _

inductive ExciseLevyAdjustmentQuestion where
  | ca30459x3 (facts : IndexAdjustment)
  | ca32473 (facts : IndexAdjustment)
  | ca40213 (facts : IndexAdjustment)
  | ca41173 (facts : IndexAdjustment)
  | ca43524 (facts : IndexAdjustment)
  | ca45869 (facts : IndexAdjustment)
  | ca46624 (facts : IndexAdjustment)
  | ca50156x13 (facts : IndexAdjustment)
  | ca8273 (facts : IndexAdjustment)
  | ca9273 (facts : IndexAdjustment)
  | ca55334 (facts : IndexAdjustment)
  | ca60633 (facts : IndexAdjustment)
  deriving Repr, ToJson, FromJson

def exciseLevyAdjustmentPlan : ExciseLevyAdjustmentQuestion → Plan Effect
  | .ca30459x3 x => levyAdjustmentRows "30459.3" x
  | .ca32473 x => levyAdjustmentRows "32473" x
  | .ca40213 x => levyAdjustmentRows "40213" x
  | .ca41173 x => levyAdjustmentRows "41173" x
  | .ca43524 x => levyAdjustmentRows "43524" x
  | .ca45869 x => levyAdjustmentRows "45869" x
  | .ca46624 x => levyAdjustmentRows "46624" x
  | .ca50156x13 x => levyAdjustmentRows "50156.13" x
  | .ca8273 x => levyAdjustmentRows "8273" x
  | .ca9273 x => levyAdjustmentRows "9273" x
  | .ca55334 x => levyAdjustmentRows "55334" x
  | .ca60633 x => levyAdjustmentRows "60633" x

abbrev exciseLevyAdjustmentRule := readPlan exciseLevyAdjustmentPlan
theorem exciseLevyAdjustment_cases (key : String) (x : ExciseLevyAdjustmentQuestion) (v : Judgments Effect) :
    resolve (exciseLevyAdjustmentRule key) x = some v ↔ permits (exciseLevyAdjustmentRule key) x v :=
  prescribed_effect _ _ _

inductive InstallmentStatementQuestion where
  | ca11253x5 (facts : StatementPeriod)
  | ca38504x5 (facts : StatementPeriod)
  | ca41127x7 (facts : StatementPeriod)
  | ca43448x5 (facts : StatementPeriod)
  | ca45609x5 (facts : StatementPeriod)
  | ca46464x5 (facts : StatementPeriod)
  | ca50138x7 (facts : StatementPeriod)
  | ca55209x5 (facts : StatementPeriod)
  | ca60493x5 (facts : StatementPeriod)
  | ca9033x5 (facts : StatementPeriod)
  | ca30354x5 (facts : StatementPeriod)
  | ca32389x5 (facts : StatementPeriod)
  | ca40167x5 (facts : StatementPeriod)
  deriving Repr, ToJson, FromJson

def installmentStatementPlan : InstallmentStatementQuestion → Plan Effect
  | .ca11253x5 x => installmentReportRows "11253.5" "11253" 20010101 x
  | .ca38504x5 x => installmentReportRows "38504.5" "38504" 20010101 x
  | .ca41127x7 x => installmentReportRows "41127.7" "41127.6" 20010101 x
  | .ca43448x5 x => installmentReportRows "43448.5" "43448" 20010101 x
  | .ca45609x5 x => installmentReportRows "45609.5" "45609" 20010101 x
  | .ca46464x5 x => installmentReportRows "46464.5" "46464" 20010101 x
  | .ca50138x7 x => installmentReportRows "50138.7" "50138.6" 20010101 x
  | .ca55209x5 x => installmentReportRows "55209.5" "55209" 20010101 x
  | .ca60493x5 x => installmentReportRows "60493.5" "60493" 20010101 x
  | .ca9033x5 x => installmentReportRows "9033.5" "9033" 20010101 x
  | .ca30354x5 x => installmentReportRows "30354.5" "30354" 20010101 x
  | .ca32389x5 x => installmentReportRows "32389.5" "32389" 20000701 x
  | .ca40167x5 x => installmentReportRows "40167.5" "40167" 20010101 x

abbrev installmentStatementRule := readPlan installmentStatementPlan
theorem installmentStatement_cases (key : String) (x : InstallmentStatementQuestion) (v : Judgments Effect) :
    resolve (installmentStatementRule key) x = some v ↔ permits (installmentStatementRule key) x v :=
  prescribed_effect _ _ _

inductive CostOfCollectionQuestion where
  | ca30354x7 (facts : Demand)
  | ca32390 (facts : Demand)
  | ca38577 (facts : Demand)
  | ca43449 (facts : Demand)
  | ca60495 (facts : Demand)
  | ca9035 (facts : Demand)
  | ca45610 (facts : Demand)
  | ca46466 (facts : Demand)
  | ca50138x8 (facts : Demand)
  | ca55211 (facts : Demand)
  | ca40168 (facts : Demand)
  | ca41127x8 (facts : Demand)
  | ca11534 (facts : Demand)
  deriving Repr, ToJson, FromJson

def costOfCollectionPlan : CostOfCollectionQuestion → Plan Effect
  | .ca30354x7 x => costRecoveryRows "30354.7" "tax" false x
  | .ca32390 x => costRecoveryRows "32390" "tax" false x
  | .ca38577 x => costRecoveryRows "38577" "tax" false x
  | .ca43449 x => costRecoveryRows "43449" "tax" false x
  | .ca60495 x => costRecoveryRows "60495" "tax" false x
  | .ca9035 x => costRecoveryRows "9035" "tax" false x
  | .ca45610 x => costRecoveryRows "45610" "fee" false x
  | .ca46466 x => costRecoveryRows "46466" "fee" false x
  | .ca50138x8 x => costRecoveryRows "50138.8" "fee" false x
  | .ca55211 x => costRecoveryRows "55211" "fee" false x
  | .ca40168 x => costRecoveryRows "40168" "surcharge" false x
  | .ca41127x8 x => costRecoveryRows "41127.8" "surcharge" false x
  | .ca11534 x => costRecoveryRows "11534" "tax" true x

abbrev costOfCollectionRule := readPlan costOfCollectionPlan
theorem costOfCollection_cases (key : String) (x : CostOfCollectionQuestion) (v : Judgments Effect) :
    resolve (costOfCollectionRule key) x = some v ↔ permits (costOfCollectionRule key) x v :=
  prescribed_effect _ _ _

inductive ElectronicEarningsOrderQuestion where
  | ca30354x6 (facts : EmployerService)
  | ca38578 (facts : EmployerService)
  | ca40169 (facts : EmployerService)
  | ca41127x9 (facts : EmployerService)
  | ca43450 (facts : EmployerService)
  | ca45611 (facts : EmployerService)
  | ca46467 (facts : EmployerService)
  | ca50138x9 (facts : EmployerService)
  | ca55212 (facts : EmployerService)
  | ca60496 (facts : EmployerService)
  | ca9036 (facts : EmployerService)
  | ca19264 (facts : EmployerService)
  | ca32387x1 (facts : EmployerService)
  deriving Repr, ToJson, FromJson

def electronicEarningsOrderPlan : ElectronicEarningsOrderQuestion → Plan Effect
  | .ca30354x6 x => employerServiceRows "30354.6" "CDTFA" 2024 x
  | .ca38578 x => employerServiceRows "38578" "CDTFA" 2024 x
  | .ca40169 x => employerServiceRows "40169" "CDTFA" 2024 x
  | .ca41127x9 x => employerServiceRows "41127.9" "CDTFA" 2024 x
  | .ca43450 x => employerServiceRows "43450" "CDTFA" 2024 x
  | .ca45611 x => employerServiceRows "45611" "CDTFA" 2024 x
  | .ca46467 x => employerServiceRows "46467" "CDTFA" 2024 x
  | .ca50138x9 x => employerServiceRows "50138.9" "CDTFA" 2024 x
  | .ca55212 x => employerServiceRows "55212" "CDTFA" 2024 x
  | .ca60496 x => employerServiceRows "60496" "CDTFA" 2024 x
  | .ca9036 x => employerServiceRows "9036" "CDTFA" 2024 x
  | .ca19264 x => employerServiceRows "19264" "FTB" 2021 x
  | .ca32387x1 x => employerServiceRows "32387.1" "Board" 2024 x

abbrev electronicEarningsOrderRule := readPlan electronicEarningsOrderPlan
theorem electronicEarningsOrder_cases (key : String) (x : ElectronicEarningsOrderQuestion) (v : Judgments Effect) :
    resolve (electronicEarningsOrderRule key) x = some v ↔ permits (electronicEarningsOrderRule key) x v :=
  prescribed_effect _ _ _

inductive ExciseEmergencyQuestion where
  | ca30185x5 (facts : Procedure.Emergency)
  | ca32253x5 (facts : Procedure.Emergency)
  | ca38405x5 (facts : Procedure.Emergency)
  | ca40065x5 (facts : Procedure.Emergency)
  | ca41054x5 (facts : Procedure.Emergency)
  | ca46153x5 (facts : Procedure.Emergency)
  | ca50111x5 (facts : Procedure.Emergency)
  | ca55041x5 (facts : Procedure.Emergency)
  | ca60208x5 (facts : Procedure.Emergency)
  | ca7656x5 (facts : Procedure.Emergency)
  | ca8754x5 (facts : Procedure.Emergency)
  | ca43154x5 (facts : Procedure.Emergency)
  | ca45152x5 (facts : Procedure.Emergency)
  deriving Repr, ToJson, FromJson

def exciseEmergencyPlan : ExciseEmergencyQuestion → Plan Effect
  | .ca30185x5 x => extensionRows "30185.5" "tax" x
  | .ca32253x5 x => extensionRows "32253.5" "tax" x
  | .ca38405x5 x => extensionRows "38405.5" "tax" x
  | .ca40065x5 x => extensionRows "40065.5" "tax" x
  | .ca41054x5 x => extensionRows "41054.5" "surcharge" x
  | .ca46153x5 x => extensionRows "46153.5" "fee" x
  | .ca50111x5 x => extensionRows "50111.5" "fee" x
  | .ca55041x5 x => extensionRows "55041.5" "tax" x
  | .ca60208x5 x => extensionRows "60208.5" "tax" x
  | .ca7656x5 x => extensionRows "7656.5" "tax" x
  | .ca8754x5 x => extensionRows "8754.5" "tax" x
  | .ca43154x5 x => extensionRows "43154.5" "tax" x
  | .ca45152x5 x => extensionRows "45152.5" "fee" x

abbrev exciseEmergencyRule := readPlan exciseEmergencyPlan
theorem exciseEmergency_cases (key : String) (x : ExciseEmergencyQuestion) (v : Judgments Effect) :
    resolve (exciseEmergencyRule key) x = some v ↔ permits (exciseEmergencyRule key) x v :=
  prescribed_effect _ _ _

inductive ImproperTransferQuestion where
  | ca30191 (facts : TransferFailure)
  | ca32261 (facts : TransferFailure)
  | ca40068 (facts : TransferFailure)
  | ca43171 (facts : TransferFailure)
  | ca45161 (facts : TransferFailure)
  | ca46161 (facts : TransferFailure)
  | ca50112x8 (facts : TransferFailure)
  | ca55051 (facts : TransferFailure)
  | ca60251 (facts : TransferFailure)
  | ca7659x91 (facts : TransferFailure)
  | ca8761 (facts : TransferFailure)
  | ca41061 (facts : TransferFailure)
  deriving Repr, ToJson, FromJson

def improperTransferPlan : ImproperTransferQuestion → Plan Effect
  | .ca30191 x => transferFailureRows "30191" "30190" x
  | .ca32261 x => transferFailureRows "32261" "32260" x
  | .ca40068 x => transferFailureRows "40068" "40067" x
  | .ca43171 x => transferFailureRows "43171" "43170" x
  | .ca45161 x => transferFailureRows "45161" "45160" x
  | .ca46161 x => transferFailureRows "46161" "46160" x
  | .ca50112x8 x => transferFailureRows "50112.8" "50112.7" x
  | .ca55051 x => transferFailureRows "55051" "55050" x
  | .ca60251 x => transferFailureRows "60251" "60250" x
  | .ca7659x91 x => transferFailureRows "7659.91" "7659.9" x
  | .ca8761 x => transferFailureRows "8761" "8760" x
  | .ca41061 x => transferFailureRows "41061" "41060" x

abbrev improperTransferRule := readPlan improperTransferPlan
theorem improperTransfer_cases (key : String) (x : ImproperTransferQuestion) (v : Judgments Effect) :
    resolve (improperTransferRule key) x = some v ↔ permits (improperTransferRule key) x v :=
  prescribed_effect _ _ _

inductive ExciseElectronicSignatureQuestion where
  | ca32263 (facts : ElectronicDocument)
  | ca40069x5 (facts : ElectronicDocument)
  | ca41063 (facts : ElectronicDocument)
  | ca45163 (facts : ElectronicDocument)
  | ca50112x10 (facts : ElectronicDocument)
  | ca55053 (facts : ElectronicDocument)
  | ca43173 (facts : ElectronicDocument)
  | ca46163 (facts : ElectronicDocument)
  | ca8763 (facts : ElectronicDocument)
  | ca30193 (facts : ElectronicDocument)
  | ca60253 (facts : ElectronicDocument)
  | ca7659x93 (facts : ElectronicDocument)
  deriving Repr, ToJson, FromJson

def exciseElectronicSignaturePlan : ExciseElectronicSignatureQuestion → Plan Effect
  | .ca32263 x => electronicRows "32263" false x
  | .ca40069x5 x => electronicRows "40069.5" false x
  | .ca41063 x => electronicRows "41063" false x
  | .ca45163 x => electronicRows "45163" false x
  | .ca50112x10 x => electronicRows "50112.10" false x
  | .ca55053 x => electronicRows "55053" false x
  | .ca43173 x => electronicRows "43173" false x
  | .ca46163 x => electronicRows "46163" false x
  | .ca8763 x => electronicRows "8763" false x
  | .ca30193 x => electronicRows "30193" false x
  | .ca60253 x => electronicRows "60253" true x
  | .ca7659x93 x => electronicRows "7659.93" true x

abbrev exciseElectronicSignatureRule := readPlan exciseElectronicSignaturePlan
theorem exciseElectronicSignature_cases (key : String) (x : ExciseElectronicSignatureQuestion) (v : Judgments Effect) :
    resolve (exciseElectronicSignatureRule key) x = some v ↔ permits (exciseElectronicSignatureRule key) x v :=
  prescribed_effect _ _ _

inductive ExcisePreparerConductQuestion where
  | ca40176 (facts : InformationUse)
  | ca41132 (facts : InformationUse)
  | ca43506 (facts : InformationUse)
  | ca45855x5 (facts : InformationUse)
  | ca46606 (facts : InformationUse)
  | ca50155x5 (facts : InformationUse)
  | ca60609x5 (facts : InformationUse)
  | ca8257 (facts : InformationUse)
  | ca9255x2 (facts : InformationUse)
  | ca32455x5 (facts : InformationUse)
  | ca38707 (facts : InformationUse)
  | ca11656 (facts : InformationUse)
  | ca30455x5 (facts : InformationUse)
  | ca55305 (facts : InformationUse)
  deriving Repr, ToJson, FromJson

def excisePreparerConductPlan : ExcisePreparerConductQuestion → Plan Effect
  | .ca40176 x => preparerRows "40176" 4 "Chapter 4 (§40051 ff.) of this part" x
  | .ca41132 x => preparerRows "41132" 4 "Chapter 4 (§41050 ff.) of this part" x
  | .ca43506 x => preparerRows "43506" 3 "Chapter 3 (§43151 ff.) of this part" x
  | .ca45855x5 x => preparerRows "45855.5" 3 "Chapter 3 (§45151 ff.) of this part" x
  | .ca46606 x => preparerRows "46606" 3 "Chapter 3 (§46151 ff.) of this part" x
  | .ca50155x5 x => preparerRows "50155.5" 3 "Chapter 3 (§50109 ff.) of this part" x
  | .ca60609x5 x => preparerRows "60609.5" 6 "Chapter 6 (§60201 ff.) of this part" x
  | .ca8257 x => preparerRows "8257" 5 "Chapter 5 (§7651 ff.) of this part" x
  | .ca9255x2 x => preparerRows "9255.2" 4 "Chapter 4 (§8751 ff.) of this part" x
  | .ca32455x5 x => preparerRows "32455.5" 6 "Chapter 6 of this part" x
  | .ca38707 x => preparerRows "38707" 5 "Chapter 5 of this part" x
  | .ca11656 x => preparerRows "11656" 2 "Chapter 2 (§11251 ff.) of this part" x
  | .ca30455x5 x => preparerRows "30455.5" 4 "Chapter 4 (§30181 ff.) of this part" x
  | .ca55305 x => preparerRows "55305" 3 "Chapter 3 (§55041 ff.) of this part" x

abbrev excisePreparerConductRule := readPlan excisePreparerConductPlan
theorem excisePreparerConduct_cases (key : String) (x : ExcisePreparerConductQuestion) (v : Judgments Effect) :
    resolve (excisePreparerConductRule key) x = some v ↔ permits (excisePreparerConductRule key) x v :=
  prescribed_effect _ _ _

inductive ExciseCertificateQuestion where
  | ca30456 (facts : NoticeProof)
  | ca32456 (facts : NoticeProof)
  | ca43504 (facts : NoticeProof)
  | ca45854 (facts : NoticeProof)
  | ca46605 (facts : NoticeProof)
  | ca55304 (facts : NoticeProof)
  | ca60610 (facts : NoticeProof)
  | ca8256 (facts : NoticeProof)
  | ca9257 (facts : NoticeProof)
  | ca50155 (facts : NoticeProof)
  deriving Repr, ToJson, FromJson

def exciseCertificatePlan : ExciseCertificateQuestion → Plan Effect
  | .ca30456 x => serviceRows "30456" x
  | .ca32456 x => serviceRows "32456" x
  | .ca43504 x => serviceRows "43504" x
  | .ca45854 x => serviceRows "45854" x
  | .ca46605 x => serviceRows "46605" x
  | .ca55304 x => serviceRows "55304" x
  | .ca60610 x => serviceRows "60610" x
  | .ca8256 x => serviceRows "8256" x
  | .ca9257 x => serviceRows "9257" x
  | .ca50155 x => serviceRows "50155" x

abbrev exciseCertificateRule := readPlan exciseCertificatePlan
theorem exciseCertificate_cases (key : String) (x : ExciseCertificateQuestion) (v : Judgments Effect) :
    resolve (exciseCertificateRule key) x = some v ↔ permits (exciseCertificateRule key) x v :=
  prescribed_effect _ _ _

inductive ExciseDeficiencyServiceQuestion where
  | ca30265 (facts : Bool)
  | ca38434 (facts : Bool)
  | ca38447 (facts : Bool)
  | ca40097 (facts : Bool)
  | ca41091 (facts : Bool)
  | ca8855 (facts : Bool)
  | ca30244 (facts : Bool)
  | ca60340 (facts : Bool)
  | ca8829 (facts : Bool)
  deriving Repr, ToJson, FromJson

def exciseDeficiencyServicePlan : ExciseDeficiencyServiceQuestion → Plan Effect
  | .ca30265 x => articleService "30265" true x
  | .ca38434 x => articleService "38434" true x
  | .ca38447 x => articleService "38447" true x
  | .ca40097 x => articleService "40097" true x
  | .ca41091 x => articleService "41091" true x
  | .ca8855 x => articleService "8855" true x
  | .ca30244 x => articleService "30244" false x
  | .ca60340 x => articleService "60340" false x
  | .ca8829 x => articleService "8829" false x

abbrev exciseDeficiencyServiceRule := readPlan exciseDeficiencyServicePlan
theorem exciseDeficiencyService_cases (key : String) (x : ExciseDeficiencyServiceQuestion) (v : Judgments Effect) :
    resolve (exciseDeficiencyServiceRule key) x = some v ↔ permits (exciseDeficiencyServiceRule key) x v :=
  prescribed_effect _ _ _

inductive ExciseEstimateNoticeQuestion where
  | ca38425 (facts : EstimateNotice)
  | ca40085 (facts : EstimateNotice)
  | ca41084 (facts : EstimateNotice)
  | ca30225 (facts : EstimateNotice)
  | ca46255 (facts : EstimateNotice)
  | ca8805 (facts : EstimateNotice)
  | ca60304 (facts : EstimateNotice)
  | ca7663 (facts : EstimateNotice)
  deriving Repr, ToJson, FromJson

def exciseEstimateNoticePlan : ExciseEstimateNoticeQuestion → Plan Effect
  | .ca38425 x => estimateRows "38425" "person" "" [.estimate,.determination,.penalty] x
  | .ca40085 x => estimateRows "40085" "person" "" [.estimate,.determination,.penalty] x
  | .ca41084 x => estimateRows "41084" "person" "" [.estimate,.determination,.penalty] x
  | .ca30225 x => estimateRows "30225" "person" "" [.estimate,.determination,.penalty] x
  | .ca46255 x => estimateRows "46255" "person" "" [.estimate,.determination,.penalty] x
  | .ca8805 x => estimateRows "8805" "user" "" [.estimate,.determination] x
  | .ca60304 x => estimateRows "60304" "delinquent person" "§60311" [.estimate,.tax,.interest,.penalty] x
  | .ca7663 x => estimateRows "7663" "delinquent supplier" "§7671" [.estimate,.tax,.penalty] x

abbrev exciseEstimateNoticeRule := readPlan exciseEstimateNoticePlan
theorem exciseEstimateNotice_cases (key : String) (x : ExciseEstimateNoticeQuestion) (v : Judgments Effect) :
    resolve (exciseEstimateNoticeRule key) x = some v ↔ permits (exciseEstimateNoticeRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
