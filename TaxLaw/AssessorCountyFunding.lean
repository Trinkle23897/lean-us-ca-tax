import TaxLaw.CountyAgencyShares
import TaxLaw.AssessorsGrants

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California (Date)
open California.Statute (plusDays)

structure AssessorOfficeFinance where
  county : String
  firstYear : Nat
  fiscalStart : Nat
  generalFundSavingAfterERAF : Bool
  newAssessor1998 : Bool
  assessorRecommendedAfterConsultation : Bool
  resolution : Date
  agreement : Date
  approvalAndParticipation : Bool
  approvedCountyAmount : Nat
  annualAppropriation : Nat
  participatingCounties : List String
  firstExtensionApproved : Bool
  missed1995OnlyForBase : Bool
  funding1994Higher : Bool
  maintainedBaseAndFunding : Bool
  disputedPaymentDue : Nat
  otherwiseAvailableLicenseFees : Nat
  deriving Repr, ToJson, FromJson

def baseAssessorYear (q : AssessorOfficeFinance) :=
  if q.missed1995OnlyForBase && q.fiscalStart >= 1996 then 1995
  else if q.funding1994Higher then 1993 else 1994

def timelyLoanBoard (q : AssessorOfficeFinance) : Date :=
  if q.firstYear == 1995 && ["Solano","San Benito"].contains q.county then ⟨1996,3,31⟩
  else if q.firstYear == 1998 && q.newAssessor1998 then ⟨1999,1,31⟩
  else ⟨q.firstYear,12,1⟩

def countyLoanYear (q : AssessorOfficeFinance) :=
  let deemed := ["Fresno","Orange","Solano","San Benito"].contains q.county &&
                q.firstYear == 1995 && q.agreement.stamp <= 19960731
  if deemed then 1995 else if q.newAssessor1998 && q.firstYear == 1998 && q.agreement.stamp <= 19990131
  then 1998 else Supp.fiscal q.agreement

def countyAdminLoan (q : AssessorOfficeFinance) : Option Nat := do
  let special := ["Solano","San Benito"].contains q.county && q.firstYear == 1995
  let cap ← Allot.limits.lookup q.county
  guard ((q.generalFundSavingAfterERAF || special) && q.approvalAndParticipation &&
    q.assessorRecommendedAfterConsultation && q.maintainedBaseAndFunding &&
    q.firstYear >= 1995 && q.firstYear ≤ q.fiscalStart && q.fiscalStart ≤ 2001 &&
    q.resolution.valid && q.resolution.stamp ≤ (timelyLoanBoard q).stamp &&
    q.agreement.valid && countyLoanYear q == q.fiscalStart)
  return min q.approvedCountyAmount cap

def programLoan (q : AssessorOfficeFinance) : List Finding :=
  let d := timelyLoanBoard q
  let start := q.firstYear >= 1995 && q.firstYear <= 2001
  let special := start && d.stamp == 19960331
  let elected := start && d.stamp == 19990131
  let award := countyAdminLoan q
  let paid := award.isSome
  let fails := paid && q.disputedPaymentDue > 0
  let rule := instructionIf paid
  let payYear := q.fiscalStart + (if q.firstExtensionApproved then 3 else 2)
  [dateIf start d ++ instructionIf start "Assessor recommendation and timely county participation resolution.",
   instructionIf (start && q.generalFundSavingAfterERAF) "Additional school revenue reduces state aid after ERAF. End eligibility when this saving ceases.",
   instructionIf special "Deem Solano and San Benito eligible under March 1996 election.",
   instructionIf elected "New assessor election allows special 1998–99 first year.",
   optionalAmount award ++ dateIf paid ⟨payYear,6,30⟩ ++ countIf paid (countyLoanYear q) ++ rule "At board request Finance may renew once for twelve months. Apply named deemed signing years.",
   rule "Enter Finance contract with listed minimum terms.",
   optionalAmount award,
   rule "Provide repayment including section 11005 interception.",
   rule "Identify proposed uses.",
   rule "Include new positions.",
   rule "Include increased automation.",
   dateIf paid ⟨q.fiscalStart+1,3,31⟩ ++ rule "Promise projections of current and subsequent year impact.",
   rule "Controller advances requested authorized loan within county ceiling.",
   optionalAmount (Allot.limits.lookup q.county),
   rule "Finance measures repayment and performance against any or all listed indicators.",
   rule "Use board sample survey.",
   rule "Use California Assessors' Association metrics.",
   rule "Check appeals backlog and Proposition 8 declines.",
   rule "Check section 469 audits.",
   rule "Check construction, transfer and supplemental backlogs.",
   rule "Consider other Director measures.",
   amountIf fails (min q.disputedPaymentDue q.otherwiseAvailableLicenseFees) ++ instructionIf fails "Upon Director notice intercept only entitled Motor Vehicle License Fee Account moneys to General Fund, reducing later allocations.",
   countIf start (baseAssessorYear q) ++ instructionIf start "Supplement staffing including contractors and assessor funding excluding 1994 budget item.",
   instructionIf start "Consult collector and involved agencies before recommendation on needs during term.",
   rule "May track each employee's work units and signed value changes by activity.",
   rule "Retain otherwise reimbursable section 95.3 costs.",
   rule "Board assists Finance on request."]

def grantFinance (q : AssessorOfficeFinance) : List Finding :=
  let inYears := q.fiscalStart >= 2002 && q.fiscalStart <= 2006
  let cap := (Allot.limits.lookup q.county).getD 0
  let participants := Allot.limits.filter fun x => q.participatingCounties.contains x.1
  let weight := (participants.map Prod.snd).sum
  let requested := min q.approvedCountyAmount cap
  let applied := inYears && q.assessorRecommendedAfterConsultation && q.resolution.valid &&
    q.maintainedBaseAndFunding && q.approvalAndParticipation &&
    q.participatingCounties.contains q.county && cap > 0
  let excess := q.annualAppropriation-60000000
  let rule := instructionIf inYears
  [rule "Continue supplemental assessor assistance after loan program.",
   rule "Elect upon assessor recommendation by county resolution. Finance transmits approved copy to Controller.",
   amountIf applied requested ++ rule "Finance may discontinue grants for failed performance.",
   rule "List detailed county uses.",
   rule "Include funded positions.",
   rule "Include added automation.",
   rule "Specify tasks and functions.",
   amountIf (applied && q.annualAppropriation >= requested) requested ++ instructionIf applied "Controller pays conditional on sufficient statewide appropriation and approved transmittal.",
   amountIf (inYears && cap > 0) cap,
   rule "Finance considers each continuing eligibility factor.",
   rule "Use board sample survey.",
   rule "Apply California Assessors' Association indicators.",
   rule "Consider appeals and Proposition 8 backlog.",
   rule "Consider mandatory audit compliance or section 2610.5 tax bill delivery.",
   rule "Consider supplemental, transfer and construction backlogs.",
   rule "Consider other Finance measures.",
   countIf inYears (baseAssessorYear q) ++ rule "Maintain county staffing and funding independently, excluding prior loan and specified 1994 item.",
   rule "Consult tax collector and involved agencies before recommendation.",
   amountIf (inYears && cap > 0) (cap-requested) ++ rule "Other administration, allocation or adjudication departments may propose use of unrequested amounts under same standards.",
   shareIf (applied && excess > 0) (excess*cap) weight ++ instructionIf (applied && excess > 0) "Transfer excess simultaneously to participating boards for property tax purposes under same reporting rules.",
   rule "May track county production and employee valuation changes by activity.",
   rule "Board assists Finance evaluation on request.",
   rule "Maintain otherwise reimbursable section 95.3 costs."]

def newCountyAssessor (day : Nat) : AssessorOfficeFinance :=
  ⟨"San Benito",1995,1995,false,false,true,⟨1996,3,30⟩,⟨1996,7,day⟩,true,95000,61000000,
    ["San Benito","San Diego"],true,false,true,true,17500,24000⟩

theorem county_table_sum_differs_from_excess_threshold :
    (Allot.limits.map Prod.snd).sum = 60000000 + 1 := Allot.stated_total

theorem deemed_agreement_covers_july :
    countyAdminLoan (newCountyAssessor 31) = some 90408 ∧
    countyAdminLoan {newCountyAssessor 31 with agreement := ⟨1996,8,1⟩} = none := by decide +kernel

structure AssessmentTechnology where
  fiscalStart : Nat
  jointPowersAuthority : Bool
  initialReceived : Bool
  priorFiscalReceipt : Nat
  priorFiscalSpending : Nat
  budget2022 : Nat
  budget2023 : Nat
  budget2024 : Nat
  missingInfoNotice : Option Date
  completeAsFiledOrCured : Option Date
  qualifyingProjectAndAccess : Bool
  revisedApproved : Bool
  thisYearApproval : Option Date
  grantAmount : Nat
  firstContractCopies : Option Date
  deriving Repr, ToJson, FromJson

def annualTechnologyBudget (q : AssessmentTechnology) :=
  match q.fiscalStart with
  | 2022 => q.budget2022
  | 2023 => q.budget2023
  | 2024 => q.budget2024
  | _ => 0

def technologyReportDue (q : AssessmentTechnology) : Option Date :=
  if q.jointPowersAuthority && q.priorFiscalReceipt > 0 &&
      2023 ≤ q.fiscalStart && q.fiscalStart ≤ 2025 then some ⟨q.fiscalStart,10,1⟩ else none

def countyTechnology (q : AssessmentTechnology) : List Finding :=
  let y := q.fiscalStart
  let active := q.jointPowersAuthority && 2022 ≤ y && y ≤ 2024
  let first := active && y == 2022
  let later := active && !first
  let cure := q.missingInfoNotice.map (plusDays 15)
  let complete := q.completeAsFiledOrCured.any (fun d => d.valid &&
    d.stamp ≤ (cure.getD ⟨2022,10,1⟩).stamp)
  let grant := q.thisYearApproval.any Date.valid
  let stand := later && q.initialReceived && q.budget2023 == 10000000 && q.budget2024 == 10000000
  let app := first && complete && q.qualifyingProjectAndAccess
  let budget := annualTechnologyBudget q
  let canPay := active && budget > 0 && q.grantAmount ≤ budget &&
    (stand || (grant && (later || app || q.revisedApproved)))
  let deadline := technologyReportDue q
  let before := instructionIf first
  let rule := instructionIf deadline.isSome
  let timely := stand || q.thisYearApproval.any (fun d => d.stamp <= (Date.mk y 11 1).stamp)
  [instructionIf active "Support assessment technology investments.",
   instructionIf active "Apply program definitions.",
   instructionIf q.jointPowersAuthority "County assessor joint powers authority.",
   instructionIf active "Finance is the department.",
   instructionIf active "Finance designates lead county to accept payments.",
   instructionIf active "County Assessors' Grant Program.",
   dateIf active ⟨2022,7,1⟩ ++ dateIf active ⟨2025,6,30⟩,
   instructionIf active "Finance administers.",
   amountIf canPay q.grantAmount ++ instructionIf deadline.isSome "Prior funding triggers report regardless of present appropriation.",
   before "Submit prescribed application or memorandum of understanding.",
   dateIf first ⟨2022,10,1⟩,
   dateIf first ⟨2022,11,1⟩ ++ instructionIf app "Approve if minimum criteria met.",
   before "Describe appropriate technology projects and objectives.",
   before "Explain deliverables and use to achieve goals.",
   before "Supply completion timeline.",
   before "Assure access for every requesting county office.",
   optionalDate (if first then cure else none) ++ instructionIf (first && cure.isSome && !complete && !q.revisedApproved) "Notify deficiencies. Deny upon failure to cure by deadline.",
   dateIf (first && canPay && !q.revisedApproved) ⟨2022,11,15⟩ ++ instructionIf (first && canPay) "Determine amount and notify Controller to pay lead county.",
   instructionIf (first && q.revisedApproved) "Revised application after denial may receive adjusted dates.",
   optionalDate (if first then q.firstContractCopies.map (plusDays 30) else none) ++ instructionIf (first && canPay) "Supply all executed third-party contracts thirty days before spending.",
   instructionIf stand "Prior funded authority need not reapply.",
   instructionIf (later && budget != 10000000) "Finance may require amended filing.",
   dateIf (later && canPay && timely) ⟨y,11,15⟩ ++ instructionIf (later && canPay && !timely) "Later remittance permitted after late approval.",
   optionalDate deadline,
   amountIf deadline.isSome q.priorFiscalSpending,
   rule "Report prior-year uses and received deliverables.",
   rule "Explain how deliverables further stated goals.",
   rule "Address adherence to project timeline.",
   rule "Explain revisions to prior reports.",
   rule "Clarify reported information at Finance request."]

def finalTechnologyYear (year : Nat) : AssessmentTechnology :=
  ⟨year,true,true,10000000,8950000,10000000,10000000,10000000,none,
    some ⟨2022,9,15⟩,true,false,none,10000000,none⟩

theorem grant_expires_before_final_report :
    annualTechnologyBudget (finalTechnologyYear 2025) = 0 ∧
    technologyReportDue (finalTechnologyYear 2025) = some ⟨2025,10,1⟩ ∧
    technologyReportDue (finalTechnologyYear 2026) = none := by decide +kernel
end TaxLaw.CorporateEarningsLaw
