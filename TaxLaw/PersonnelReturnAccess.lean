import TaxLaw.CaliforniaReturnScope
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
inductive EmployeeRightsBasis where
  | stateCivilService | dills | other
  deriving Repr, DecidableEq, ToJson, FromJson
inductive PersonnelParty where
  | employeeOrFormer (isOrMayBeAdministrativeParty : Bool)
  | authorizedCounsel (employeeAskedInWriting : Bool)
  | ftbOfficerOrEmployee (necessaryForStateInterest : Bool)
  | authorizedAdjudicatorOrStaff (relatedHearingAdjudicationOrAppeal : Bool)
  | other
  deriving Repr, ToJson, FromJson
def personnelRole : PersonnelParty → Nat
  | .employeeOrFormer true => 1 | .authorizedCounsel true => 2
  | .ftbOfficerOrEmployee true => 3 | .authorizedAdjudicatorOrStaff true => 4 | _ => 0
structure PersonnelProceeding where
  legalBasis : EmployeeRightsBasis
  recipient : PersonnelParty
  solelyForCurrentOrFormerFTBEmployeeRightsOrPreparation : Bool
  relevanceAndMaterialityFinding : Bool
  coveredReturnOrInformation : Bool
  recipientReceivedAsAuthorizedHere : Bool
  unauthorizedOnwardDisclosure : Bool
  deriving Repr, ToJson, FromJson
def staffRightsDisclosure (q : PersonnelProceeding) :=
  q.legalBasis != .other && personnelRole q.recipient != 0 && q.solelyForCurrentOrFormerFTBEmployeeRightsOrPreparation &&
    q.relevanceAndMaterialityFinding && q.coveredReturnOrInformation
def employeeRightsRows (src : String) (q : PersonnelProceeding) : Plan Effect :=
  let eligible := staffRightsDisclosure q
  let role := personnelRole q.recipient
  ⟨src,[directRow eligible "FTB may disclose only for this action or its preparation to the extent potentially relevant and material.",
    directRow (eligible && role == 1) "Employee or former employee who is or may be a party.",
    directRow (eligible && role == 2) "Duly authorized representative on written request.",
    directRow (eligible && role == 3) "FTB personnel to the extent necessary to advance or protect state interests.",
    directRow (eligible && role == 4) "Authorized adjudicator or staff for related proceedings.",
    directRow (q.legalBasis != .other) "An enumerated personnel rights law applies.",
    directRow (q.legalBasis == .stateCivilService) "State Civil Service Act.",
    directRow (q.legalBasis == .dills) "Ralph C. Dills Act.",
    directRow (q.recipientReceivedAsAuthorizedHere && q.unauthorizedOnwardDisclosure)
      "Unauthorized disclosure subject to criminal penalty and civil liability under this part."]⟩
def personnelRecordsCase : PersonnelProceeding := ⟨.dills,.authorizedCounsel true,true,true,true,true,false⟩
theorem counsel_needs_written_request :
    staffRightsDisclosure personnelRecordsCase ∧
    !staffRightsDisclosure {personnelRecordsCase with recipient := .authorizedCounsel false} ∧
    !staffRightsDisclosure {personnelRecordsCase with legalBasis := .other} := by decide +kernel

inductive PensionRecordsPurpose where
  | unclaimedBenefits | annualStatements | requiredEarlyRetireeData | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure PensionExchange where
  day : Date
  purpose : PensionRecordsPurpose
  calpersRecipient : Bool
  identificationOrLocationData : Bool
  incomeReturnOrRequiredRecord : Bool
  sourcePart : RevenuePart
  federalLawAllows : Bool
  soleSpecifiedPurpose : Bool
  obtainedHere : Bool
  otherDisclosure : Bool
  ftbReview : Bool
  deriving Repr, ToJson, FromJson
def pensionRecordUse (p : PensionExchange) :=
  p.day.valid && p.day.stamp ≥ 20101019 && p.calpersRecipient && p.identificationOrLocationData &&
    p.incomeReturnOrRequiredRecord && (p.sourcePart == .personalIncome || p.sourcePart == .administration) &&
    p.federalLawAllows && p.soleSpecifiedPurpose && p.purpose != .other &&
    (p.purpose != .requiredEarlyRetireeData || p.day.stamp < 20160630)
def pensionAccessRows (src : String) (p : PensionExchange) : Plan Effect :=
  let ok := pensionRecordUse p
  let temporary := p.purpose == .requiredEarlyRetireeData
  ⟨src,[directRow ok "FTB may supply CalPERS names, addresses or other identifying or locating information.",
    directRow (ok && !temporary) "Disburse unclaimed benefits or distribute annual member statements.",
    directRow (ok && temporary) "Use only for required Early Retiree Reinsurance Program data." ++
      [clause (temporary && p.day.stamp == 20160630) False (.review "Check the treatment of the June 30, 2016 sunset date.")],
    directRow p.obtainedHere "No other disclosure or use by CalPERS, agents or current or former personnel." ++
      directRow (p.obtainedHere && p.otherDisclosure) "Unauthorized disclosure is a misdemeanor.",
    directRow p.obtainedHere "FTB may review only compliance with the statutory uses." ++
      directRow (p.obtainedHere && p.ftbReview) "CalPERS must grant access. FTB reports all findings to CalPERS."]⟩
def pensionExchangeCase : PensionExchange :=
  ⟨⟨2025,1,1⟩,.annualStatements,true,true,true,.personalIncome,true,true,true,false,true⟩
theorem sunsets_only_early_retiree_data :
    pensionRecordUse pensionExchangeCase ∧
    !pensionRecordUse {pensionExchangeCase with purpose := .requiredEarlyRetireeData} ∧
    pensionRecordUse {pensionExchangeCase with purpose := .requiredEarlyRetireeData, day := ⟨2016,6,29⟩} :=
  by decide +kernel
end TaxLaw.StateProcedureLaw
