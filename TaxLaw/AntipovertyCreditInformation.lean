import California.Interpretation
import TaxLaw.FranchiseRightsAdministration
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

inductive OutreachDepartment where
  | education | employmentDevelopment | healthCareServices | socialServices | other
  deriving Repr, DecidableEq, ToJson, FromJson
inductive OutreachProgram where
  | freeOrReducedMeals | nationalSchoolLunch | unemploymentInsurance | mediCal
  | calFresh | calWorks | other
  deriving Repr, DecidableEq, ToJson, FromJson
def matchesProgram (a : OutreachDepartment) (p : OutreachProgram) : Bool :=
  match a with
  | .education => p == .freeOrReducedMeals || p == .nationalSchoolLunch
  | .employmentDevelopment => p == .unemploymentInsurance
  | .healthCareServices => p == .mediCal
  | .socialServices => p == .calFresh || p == .calWorks
  | .other => false
def exchangeDepartment (a : OutreachDepartment) := a == .socialServices || a == .healthCareServices
structure AidAudience where
  noticeDay : Date
  taxableYearBegins : Date
  differentIRCDateSpecificallyProvided : Option Date
  californiaEmployer : Bool
  subjectToUI : Bool
  mustProvideUI : Bool
  employeeCoveredByEmployerUI : Bool
  department : OutreachDepartment
  program : OutreachProgram
  recipientInProgram : Bool
  workingPoorHousehold : Bool
  deriving Repr, ToJson, FromJson
def reportingEmployer (x : AidAudience) := x.californiaEmployer && x.subjectToUI && x.mustProvideUI
def notifiedWorker (x : AidAudience) := reportingEmployer x && x.employeeCoveredByEmployerUI
def reportingDepartment (x : AidAudience) := matchesProgram x.department x.program
def publicAidRecipient (x : AidAudience) := reportingDepartment x && x.recipientInProgram
def outreachIRCDate (x : AidAudience) : Option Date := do
  guard x.taxableYearBegins.valid
  match x.differentIRCDateSpecificallyProvided with
  | some d => if d.valid then some d else none
  | none => California.Construction.specifiedDate x.taxableYearBegins.year
def vitaDefinition := "VITA provides free basic federal and state personal return preparation managed by IRS, operated by its partners and trained volunteers."
def calFileDefinition := "CalFile is FTB's free direct online state personal return preparation and electronic filing program."
def antipovertyActRows (src : String) (x : AidAudience) : Plan Effect :=
  if src == "19850" then
    ⟨src,[directRow true "This part may be cited as the Earned Income Tax Credit Information Act."]⟩
  else if src == "19851" then
    ⟨src,[
      directRow true "Apply the legislative findings and outreach objectives of this act.",
      directRow true "Federal EITC began in 1975 to offset Medicare and Social Security payroll tax burdens and encourage employment.",
      directRow true "Low participation leaves hundreds of millions of federal dollars unclaimed by working Californians.",
      directRow true "California authorized its EITC in 2015 to reinforce the federal program's antipoverty impact.",
      directRow x.workingPoorHousehold "State shall facilitate information on federal and California EITC under §19551.3 to ease tax burdens, enhance incomes and secure federal and state credits and federal dollars.",
      directRow true "Seek cost-effective assistance for eligible taxpayers to claim antipoverty credits and find free tax preparation.",
      directRow (notifiedWorker x) "Provide information through the employer.",
      directRow (publicAidRecipient x) "Provide information through the responsible public agency."]⟩
  else
    let agency := reportingDepartment x
    let d := outreachIRCDate x
    let after2017 := x.noticeDay.valid && x.noticeDay.year ≥ 2017
    let after2024 := after2017 && x.noticeDay.year ≥ 2024
    ⟨src,[
      directRow true "Use these definitions throughout the Information Act.",
      directRow (reportingEmployer x) "Covered California employer has a mandatory unemployment insurance obligation.",
      directRow x.employeeCoveredByEmployerUI "Employee is covered under the employer's unemployment insurance.",
      directRow true "Federal EITC refers to IRC §32.",
      directRow true "California EITC refers to RTC §17052.",
      directRow agency "This department and program serve the statutory audience.",
      directRow (agency && x.department == .education) "Department of Education school meal or national lunch program data.",
      directRow (agency && x.department == .employmentDevelopment) "Employment Development Department unemployment insurance data.",
      directRow (agency && x.department == .healthCareServices) "Health Care Services Medi-Cal data.",
      directRow (agency && x.department == .socialServices) "Social Services CalFresh or CalWORKs data.",
      directRow true "Antipoverty credits are designed to relieve poverty and tax burdens in low-income households.",
      directRow true vitaDefinition,directRow true calFileDefinition,
      [clause d.isSome False (.instruction "Use Title 26 and amendments on the §17024.5 specified date unless a different date is specifically provided."),
       clause d.isSome False (.deadline (d.getD x.noticeDay)),
       clause d.isNone False (.review "Check the specified federal-law date for this taxable year.")],
      directRow after2017 "Chapter 294 amendments apply to these notices.",
      directRow after2024 "Chapter 55 amendments apply to these notices."]⟩

inductive AidLanguage where
  | earningAndEligibility | vita | federalRefundableAndBenefits | medicaid | ssi | snap
  | lowIncomeHousing | tanf | federalReturnFormAndIRS | stateRefundableAndBenefits
  | fosterCreditAgesAndBenefits | stateReturn3514AndFTB | vitaFilingAndLocations | calFileAccess
  deriving Repr, DecidableEq, ToJson, FromJson
def noticeLanguage : List AidLanguage :=
  [.earningAndEligibility,.vita,.federalRefundableAndBenefits,.medicaid,.ssi,.snap,
   .lowIncomeHousing,.tanf,.federalReturnFormAndIRS,.stateRefundableAndBenefits,
   .fosterCreditAgesAndBenefits,.stateReturn3514AndFTB,.vitaFilingAndLocations,.calFileAccess]
def allNoticeTopics (elements : List AidLanguage) := noticeLanguage.all elements.contains
structure AidNoticeText where
  audience : AidAudience
  -- Identify substantive topics in the proposed wording. A missing
  -- topic calls for review of substantial equivalence.
  elements : List AidLanguage
  deriving Repr, ToJson, FromJson
def noticeTextRows (src : String) (q : AidNoticeText) : Plan Effect :=
  let d := q.audience.noticeDay
  let covered := notifiedWorker q.audience || publicAidRecipient q.audience
  let current := d.valid && d.year ≥ 2024 && covered
  let item (topic : AidLanguage) (rule : String) :=
     [clause current False (Effect.instruction rule),
      clause (current && !q.elements.contains topic) False (.review "Review substantial equivalence for this topic.")]
  ⟨src,[
    [clause current False (.instruction "Employee and public assistance notices must substantially convey the prescribed text."),
     clause (current && allNoticeTopics q.elements) False (.instruction "All substantive topics of the notice are present.")],
    directRow current "Beginning of the prescribed notice.",
    item .earningAndEligibility "Inform recipients that eligibility depends on annual earnings.",
    item .vita vitaDefinition,
    item .federalRefundableAndBenefits "Federal EITC is refundable for low-income workers and families. It does not affect certain public benefits and typically does not count in eligibility for the following programs.",
    item .medicaid "Include Medicaid.",item .ssi "Include Supplemental Security Income.",
    item .snap "Include SNAP.",item .lowIncomeHousing "Include low-income housing.",item .tanf "Include TANF payments.",
    item .federalReturnFormAndIRS "Federal return and EITC form in the federal return booklet. Refer to irs.gov for eligibility and other antipoverty credits.",
    item .stateRefundableAndBenefits "California EITC and YCTC are similar refundable credits for low-income working individuals and families and do not affect certain public assistance benefits.",
    item .fosterCreditAgesAndBenefits "FYTC is refundable for current or former foster youth ages 18 through 25 who were in care at 13 or older. Certain public benefits are unaffected.",
    item .stateReturn3514AndFTB "Attach Form FTB 3514 to the California return. Search CalEITC at ftb.ca.gov for requirements and form questions.",
    item .vitaFilingAndLocations "VITA offers eligible persons free federal and state return preparation and filing. Search VITA at ftb.ca.gov for locations and hours.",
    item .calFileAccess "Eligible taxpayers may directly e-file a free California return. Search CalFile at ftb.ca.gov.",
    directRow current "End of the prescribed notice.",
    directRow (d.valid && d.year ≥ 2017) "Chapter 294 amendments apply to notices furnished since January 1, 2017.",
    directRow (d.valid && d.year ≥ 2024) "Current text applies beginning January 1, 2024."]⟩
def creditNoticeAudience (year : Nat) : AidAudience :=
  ⟨⟨year,1,28⟩,⟨year-1,1,1⟩,none,true,true,true,true,.socialServices,.calFresh,true,true⟩
def missingFosterNotice : AidNoticeText :=
  ⟨creditNoticeAudience 2026,noticeLanguage.filter (· != .fosterCreditAgesAndBenefits)⟩
theorem coverage_and_notice_content :
    ¬matchesProgram .education .calWorks ∧ matchesProgram .socialServices .calWorks ∧
    outreachIRCDate (creditNoticeAudience 2026) = some ⟨2025,1,1⟩ ∧
    ¬allNoticeTopics missingFosterNotice.elements ∧ allNoticeTopics noticeLanguage := by decide +kernel
end TaxLaw.StateProcedureLaw
