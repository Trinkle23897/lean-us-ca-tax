import TaxLaw.QualificationThroughCoverage
import TaxLaw.DisasterRelief

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California ReceiptsLaw

def applicableDisasterDate (d : RecoveryFacts) : Date :=
  let later := if d.declaration.stamp > d.firstIncident.stamp then d.declaration else d.firstIncident
  if later.stamp < 20221229 then ⟨2022,12,29⟩ else later

def majorDisaster72 (d : RecoveryFacts) :=
  d.firstIncident.valid && d.declaration.valid && d.major401Stafford &&
  d.notSolely2020section301 && d.declaration.stamp > 20201227

inductive LoanPlan72
  | trust401 | plan403a | employer403b | former | government
  deriving BEq, Repr, ToJson, FromJson

structure ParticipantBorrowing where
  plan : LoanPlan72
  proceedsOn : Date
  advance : Nat
  otherLoansAtOrigination : Nat
  highestBalanceDuringYearBefore : Nat
  vestedPV : Nat
  deductibleEmployeeBalance : Nat
  assignedOrPledged : Bool
  fromPurchasedContract : Bool
  termMonthsAfterPermittedSuspension : Nat
  acquirePrincipalHome : Bool
  levelQuarterlyOrRegulatoryException : Bool
  cardLikeLoan : Bool
  otherwiseDeductibleInterestOnExceptedLoan : Nat
  sinceFirstKeyEmployeeDay : Bool
  securedBy402g3AOrC : Bool
  loss : RecoveryFacts
  lastIncidentDay : Date
  outstandingAfterApplicableDate : Bool
  installmentDueOn : Option Date
  deriving Repr, FromJson, ToJson

def disasterBorrower (q : ParticipantBorrowing) :=
  majorDisaster72 q.loss && q.loss.homeInAreaDuringFEMAIncident && q.loss.economicLoss

def temporaryLoanLimit (q : ParticipantBorrowing) :=
  disasterBorrower q && (applicableDisasterDate q.loss).stamp ≤ q.proceedsOn.stamp &&
    q.proceedsOn.stamp ≤ (finalDay180 q.loss).stamp

def revisedDueDay72 (q : ParticipantBorrowing) : Option Date := do
  let due ← q.installmentDueOn
  guard (disasterBorrower q && q.outstandingAfterApplicableDate && due.valid &&
    q.lastIncidentDay.valid && q.loss.firstIncident.stamp ≤ q.lastIncidentDay.stamp &&
    q.loss.firstIncident.stamp ≤ due.stamp && due.stamp ≤ (Statute.plusDays 180 q.lastIncidentDay).stamp)
  return ISO.afterMonths due 12

def cashLimit72 (q : ParticipantBorrowing) :=
  (if temporaryLoanLimit q then 100000 else 50000) -
    (q.highestBalanceDuringYearBefore-q.otherLoansAtOrigination)

def vestedForLoans (q : ParticipantBorrowing) := q.vestedPV-q.deductibleEmployeeBalance
def vestedLimit72 (q : ParticipantBorrowing) :=
  max 10000 (if temporaryLoanLimit q then vestedForLoans q else vestedForLoans q / 2)

def exemptBorrowing72 (q : ParticipantBorrowing) : Option Nat := do
  guard (q.proceedsOn.valid && q.deductibleEmployeeBalance ≤ q.vestedPV)
  if q.cardLikeLoan || !q.levelQuarterlyOrRegulatoryException ||
    (!q.acquirePrincipalHome && q.termMonthsAfterPermittedSuspension > 60) then return 0
  let available := min (cashLimit72 q) (vestedLimit72 q) - q.otherLoansAtOrigination
  return min available q.advance

def planBorrowingRules (q : ParticipantBorrowing) : List Finding :=
  let portion := exemptBorrowing72 q
  let incident := majorDisaster72 q.loss
  let disaster := temporaryLoanLimit q
  let extension := revisedDueDay72 q
  let delay := extension.isSome
  let limitsInterest := portion.getD 0 > 0 && (q.sinceFirstKeyEmployeeDay || q.securedBy402g3AOrC)
  [instructionIf true "Apply the distribution rule to direct and indirect plan borrowing.",
   optionalAmount (portion.map (q.advance - ·)),
   amountIf q.assignedOrPledged q.advance,
   optionalAmount portion,
   amountIf true (cashLimit72 q),
   amountIf true q.highestBalanceDuringYearBefore,
   amountIf true q.otherLoansAtOrigination,
   amountIf true (vestedLimit72 q),
   amountIf true (vestedForLoans q),
   instructionIf (!q.acquirePrincipalHome && q.termMonthsAfterPermittedSuspension > 60) "Deem the loan distributed if its terms exceed five years.",
   instructionIf q.acquirePrincipalHome "Waive the five-year test for acquisition and timely principal-residence use as determined on origination.",
   instructionIf (!q.levelQuarterlyOrRegulatoryException) "Require substantially level amortization at least quarterly throughout, subject to regulatory relief.",
   instructionIf q.cardLikeLoan "Deny the loan exception to credit card and similar draws.",
   instructionIf true "Compute consolidated limits.",
   instructionIf true "Aggregate employers under sections 414(b), (c), and (m).",
   instructionIf true "Combine all plans of that employer.",
   amountIf limitsInterest q.otherwiseDeductibleInterestOnExceptedLoan,
   instructionIf limitsInterest "Deny interest deductions during the restricted period.",
   instructionIf q.sinceFirstKeyEmployeeDay "Restrict starting on the first day of section 416(i) key status.",
   instructionIf q.securedBy402g3AOrC "Restrict while secured by specified elective deferrals.",
   instructionIf true "Apply the plan definitions below.",
   instructionIf true "Treat the following as qualified employer plans.",
   instructionIf (q.plan == .trust401) "Section 401(a) plan with section 501(a) exempt trust.",
   instructionIf (q.plan == .plan403a) "Section 403(a) annuity plan.",
   instructionIf (q.plan == .employer403b) "Employer-funded 403(b) annuity.",
   instructionIf (q.plan == .former || q.plan == .government) "Include formerly qualified or so determined plans and governmental plans.",
   instructionIf (q.plan == .government) "Include public employees of federal, state or subdivision governments and their agencies or instrumentalities.",
   instructionIf q.fromPurchasedContract "Treat loans and assignments under purchased contracts as plan borrowing.",
   instructionIf disaster "Apply the special disaster loan limits.",
   amountIf disaster 100000,
   amountIf disaster (vestedForLoans q),
   instructionIf delay "Permit delay for an outstanding loan.",
   optionalDate extension,
   instructionIf delay "May adjust later installments for the delay and accrued interest.",
   instructionIf delay "May disregard the authorized interval in the repayment term and five-year limit.",
   instructionIf incident "Classify disaster loan relief individually.",
   instructionIf incident "Require both home exposure and economic loss.",
   instructionIf (incident && q.loss.homeInAreaDuringFEMAIncident) "Principal abode lay in the declared area during the incident.",
   instructionIf (incident && q.loss.economicLoss) "Require economic loss caused by the disaster.",
   instructionIf disaster "Apply the temporary loan limits throughout the statutory period.",
   dateIf incident (applicableDisasterDate q.loss),
   dateIf incident (ReceiptsLaw.finalDay180 q.loss),
   instructionIf incident "Use the statutory disaster definitions.",
   instructionIf incident "Read the date, disaster area and incident under 72(t)(11).",
   reviewIf incident "Check the printed reference to 72(t)(8) against the express loan period in 72(p)(6)(C)(ii)."]

def disasterLoan72 (days : Nat) : ParticipantBorrowing :=
  let d := ReceiptsLaw.fire days
  ⟨.trust401,d.paid,70000,5000,30000,100000,0,false,false,60,false,true,false,1500,
   false,true,d,⟨2025,3,1⟩,true,some ⟨2025,8,28⟩⟩

set_option maxRecDepth 200000 in
theorem day_180_allows_larger_loan_but_ends_distribution_window :
    exemptBorrowing72 (disasterLoan72 180) = some 70000 ∧
    exemptBorrowing72 (disasterLoan72 181) = some 20000 ∧
    (disaster (fire 180)).map (·.reliefFromAdditionalTax) = some 0 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
