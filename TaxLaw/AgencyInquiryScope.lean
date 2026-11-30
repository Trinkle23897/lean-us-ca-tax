import TaxLaw.FranchiseRightsAdministration

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw

inductive InvestigationMethod where
  | oralInquiry | writtenInquiry | electronicInterception | overtObservation
  | covertObservation | photography | informant | other
  deriving Repr, DecidableEq, ToJson, FromJson
inductive OfficialRole where
  | authorize | require | conduct | none
  deriving Repr, DecidableEq, ToJson, FromJson
-- Evaluate one act at a time. Permission to exchange information only
-- shields that exchange. Other acts of surveillance get their own inquiry.
structure Inquiry where
  officialOrEmployeeActingInAdministeredLaw : Bool
  role : OfficialRole
  knowing : Bool
  method : InvestigationMethod
  taxAdministrationPurpose : Bool
  feeAdministrationPurpose : Bool
  otherwiseLawfulOrganizedCrimeInvestigation : Bool
  informationExchange : Bool
  investigatedViolations : List String -- One tax kind per distinct alleged violation.
  fppcPoliticalReformActAudit : Bool
  performingOtherNontaxStatutoryDuty : Bool
  deriving Repr, ToJson, FromJson
def investigating (q : Inquiry) :=
  q.method == .oralInquiry || q.method == .writtenInquiry
def watching (q : Inquiry) :=
  [InvestigationMethod.electronicInterception,.overtObservation,.covertObservation,
   .photography,.informant].contains q.method
def inquiryBar (fee : Bool) (q : Inquiry) :=
  q.officialOrEmployeeActingInAdministeredLaw && q.role != .none && q.knowing &&
    (investigating q || watching q) &&
    !(if fee then q.feeAdministrationPurpose else q.taxAdministrationPurpose)
def allowedExchange (taxKinds : List String) (q : Inquiry) :=
  q.informationExchange && q.investigatedViolations.length ≥ 2 &&
    taxKinds.any q.investigatedViolations.contains
def otherwiseAuthorized (ftb : Bool) (q : Inquiry) :=
  ftb && (q.fppcPoliticalReformActAudit || q.performingOtherNontaxStatutoryDuty)
def exceptInquiry (ftb : Bool) (taxKinds : List String) (q : Inquiry) :=
  q.otherwiseLawfulOrganizedCrimeInvestigation || allowedExchange taxKinds q || otherwiseAuthorized ftb q
def disciplineRows (src : String) (ftb fee : Bool) (taxKinds : List String) (q : Inquiry) : Plan Effect :=
  let ban := inquiryBar fee q
  let excepted := exceptInquiry ftb taxKinds q
  let general := [
    [clause ban excepted (Effect.instruction "Do not knowingly authorize, require or conduct this investigation or surveillance.")],
    [clause ban excepted (.instruction "Subject to State Civil Service Act discipline including dismissal or discharge.")],
    directRow q.otherwiseLawfulOrganizedCrimeInvestigation "Lawful organized-crime investigation is excepted.",
    directRow (allowedExchange taxKinds q) "Preserve this information exchange in a multiple-violation investigation.",
    directRow (investigating q || watching q) "Use the section's coverage of inquiries and monitoring.",
    directRow (investigating q) "Investigation includes oral or written inquiry to any person, organization or government agency.",
    directRow (watching q) "Surveillance includes monitoring persons, places or events or using informants."]
  let special := directRow (otherwiseAuthorized ftb q)
      "Preserve audits for FPPC under the Political Reform Act of 1974 and performance of other nontax duties."
  ⟨src,if ftb then general ++ [special] else general⟩
def inquiryExample : Inquiry :=
  ⟨true,.require,true,.writtenInquiry,false,false,false,true,["income tax","unrelated"],false,false⟩
theorem multiple_violations_need_this_tax :
    allowedExchange ["income tax","franchise tax"] inquiryExample ∧
    allowedExchange ["underground storage tank fee"] inquiryExample = false ∧
    inquiryBar false {inquiryExample with role := .none} = false := by decide +kernel

end TaxLaw.StateProcedureLaw
