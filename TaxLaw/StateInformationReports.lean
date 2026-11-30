import TaxLaw.ReadingEveryParagraph
import TaxLaw.ImputedUnderpayments
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)

inductive Payee18639 where
 | corporation | organization23701OrIRA | federal | stateGroup | foreignGovernment | international
 | foreignCentralBank | requiredRegisteredDealer | reit856 | registeredAllYear1940 | commonTrust17671 | trust664c
 | other
 deriving Repr,ToJson,FromJson,DecidableEq

-- Recipient types include the specified political subdivisions and wholly
-- owned agencies and instrumentalities. Totals are per payee per year.
structure InterestAmounts where
  recipient : Payee18639
  dividend852b5Not17145Cents : Nat
  passedAsNomineeFederallyExemptButTaxableInStateCents : Nat
  deriving Repr,ToJson,FromJson

def reportInterest (i : InterestAmounts) :=
  i.recipient == .other && (i.dividend852b5Not17145Cents≥1000 ||
      i.passedAsNomineeFederallyExemptButTaxableInStateCents≥1000)

inductive CashedKind where
 | government (treatedAsGovernment1789_35 : Bool)
 | payroll (wagesWithheld treatedAsPayroll1789_35 : Bool)
 | drawnOnOwnAccount (presentedByMaker : Bool)
 | otherCheckOrEquivalent
 deriving Repr,DecidableEq,ToJson,FromJson

def omitCheck : CashedKind → Bool
 | .government true | .payroll true true | .drawnOnOwnAccount true => true
 | _ => false

structure CashedChecks where
  inBusiness1789_31 : Bool
  forOnePersonInCourseOfBusiness : List (Date × CashedKind × Nat)
  year : Nat
  failureToFileOrIncomplete : Bool
  willfulConviction : Bool
  corporation : Bool
  deriving Repr,ToJson,FromJson

def cashedThisYear (q : CashedChecks) :=
  q.forOnePersonInCourseOfBusiness.filter fun item => item.1.year==q.year
def coveredChecks (q : CashedChecks) :=
  (((cashedThisYear q).filter fun item => !omitCheck item.2.1).map (·.2.2)).sum
def reportCashing (q : CashedChecks) :=
   q.inBusiness1789_31 && (cashedThisYear q).all (·.1.valid) && coveredChecks q>1000000

inductive StateBusiness where
 | contract | license | subcontract
 deriving Repr,ToJson,FromJson,DecidableEq

inductive SpecialReport where
 | checkCashing (q : CashedChecks)
 | wageCollection (withholdingRequired : Bool)
 | interestInState (i : InterestAmounts)
 | agencyContracts (agency11000 : Bool) (typeOfBusiness : StateBusiness)
     (extendedByFTB : Bool) (valueCents : Nat) (classMinimumCents : Option Nat)
 | originalIssue (subjectIssuer reported1275c2 : Bool)
 deriving Repr,ToJson,FromJson

def reportsToState : SpecialReport → Plan AuditOutcome
 | .checkCashing q =>
    let files := reportCashing q
    let failed := files && q.failureToFileOrIncomplete
    let kinds := (cashedThisYear q).map (·.2.1)
    ⟨"18631.7",[
    [clause True False (.cents (coveredChecks q)),
     clause files False (.instruct "File a check-cashing information return with FTB."),
     clause (¬(cashedThisYear q).all (·.1.valid)) False .dateOrTimeFactsNeeded],
    [clause files False (.deadline (some (California.Statute.plusDays 90 ⟨q.year,12,31⟩)))],
    [clause files False (.instruct "Identify the presenter by name, address, TIN and required identifying information.")],
    [clause files False (.instruct "Include the dates and amounts of covered transactions.")],
    [clause True False (.instruct "Apply these definitions to all transactions for the same person in the year.")],
    [clause True False (.check (q.inBusiness1789_31))],
    [clause True False (.instruct "Include warrants, drafts, money orders and equivalent commercial paper.")],
    [clause True False (.check (kinds.contains (.government true)))],
    [clause True False (.check (kinds.contains (.payroll true true)))],
    [clause True False (.check (kinds.contains (.drawnOnOwnAccount true)))],
    [clause True False (.check (failed))],
    [clause failed False (.instruct "Apply 6721/6724 with FTB substituted for Secretary.")],
    [clause (failed ∧ q.willfulConviction) False (.cents (if q.corporation then 10000000 else 2500000)),
     clause (failed ∧ q.willfulConviction) False (.instruct "Maximum fine shown. Alternatives include county jail up to one year, Penal Code 1170(h) imprisonment, or both fine and imprisonment. Add prosecution costs.")]]⟩
 | .wageCollection wages =>
    sentence "18632" (clause wages False (.instruct "EDD administers reporting, collection, employer refunds and enforcement under UIC division 6."))
 | .interestInState i =>
    let report := reportInterest i
    let exempt := i.recipient  !=  .other
    ⟨"18639",[
    [clause report False (.instruct "Submit prescribed information in addition to 18631(c)(8).")],
    [clause (i.dividend852b5Not17145Cents≥1000) exempt (.cents i.dividend852b5Not17145Cents)],
    [clause (i.passedAsNomineeFederallyExemptButTaxableInStateCents≥1000) exempt (.cents i.passedAsNomineeFederallyExemptButTaxableInStateCents)],
    [clause True False (.check (exempt))],
    [clause True False (.check (i.recipient == .corporation))],
    [clause True False (.check (i.recipient == .organization23701OrIRA))],
    [clause True False (.check (i.recipient == .federal))],
    [clause True False (.check (i.recipient == .stateGroup))],
    [clause True False (.check (i.recipient == .foreignGovernment))],
    [clause True False (.check (i.recipient == .international))],
    [clause True False (.check (i.recipient == .foreignCentralBank))],
    [clause True False (.check (i.recipient == .requiredRegisteredDealer))],
    [clause True False (.check (i.recipient == .reit856))],
    [clause True False (.check (i.recipient == .registeredAllYear1940))],
    [clause True False (.check (i.recipient == .commonTrust17671))],
    [clause True False (.check (i.recipient == .trust664c))],
    [clause report False (.instruct "Furnish each named payee a statement as required under the IRC.")]]⟩
 | .agencyContracts agency kind extended cost minimum =>
    let covered := agency && (kind == .contract || extended)
    let below := minimum.any (fun m => cost<m)
    let report := covered && !below
    ⟨"18646",[
    [clause covered below (.instruct "Agency head must file as prescribed.")],
    [clause report False (.instruct "Report each person's name, address, business entity type and TIN.")],
    [clause report False (.instruct "Include any further FTB information.")],
    [clause True False (.check (agency && extended))],
    [clause True False (.check (extended && kind == .license))],
    [clause True False (.check (extended && kind == .subcontract))],
    [clause True False (.check (below))]]⟩
 | .originalIssue eligible issuer =>
    sentence "18649" (clause (eligible ∧ issuer) False (.instruct "Send FTB a copy of the 1275(c)(2) information at its prescribed time and manner."))

def severalChecks (extra : Nat) : CashedChecks :=
   ⟨true,[(⟨2025,3,14⟩,.government true,450000),(⟨2025,3,14⟩,.otherCheckOrEquivalent,600000),
       (⟨2025,12,31⟩,.otherCheckOrEquivalent,400000+extra),(⟨2026,1,2⟩,.otherCheckOrEquivalent,500000)],
        2025,false,false,false⟩

theorem checks_by_person_and_year : !reportCashing (severalChecks 0) && reportCashing (severalChecks 1) :=
   by decide +kernel
theorem separate_interest_thresholds :
   !reportInterest ⟨.other,999,999⟩ && reportInterest ⟨.other,1000,0⟩ &&
    !reportInterest ⟨.trust664c,1000,1000⟩ := by decide +kernel


abbrev SpecialReportOutcome := Judgments AuditOutcome
abbrev stateReportsRule := readPlan reportsToState

theorem stateReports_cases (k : String) (x : SpecialReport) (v : SpecialReportOutcome) :
    resolve (stateReportsRule k) x=some v ↔ permits (stateReportsRule k) x v :=
  prescribed_effect (stateReportsRule k) x v
end TaxLaw.HouseholdCreditsLaw
