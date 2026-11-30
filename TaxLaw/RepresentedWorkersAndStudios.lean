import TaxLaw.FederalRateYears
import TaxLaw.WorkforceAgreements
import TaxLaw.StudioWorkObligations

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open StateCreditLaw

def unionCreditLines (s : UnionClaim × DuesRecord) : List EstimateLine :=
  let x := s.1
  let y := s.2
  let ready := x.taxYear≥2024
  let m := asMember x
  let a := Incentives.eligibleMember m
  let p := memberClaim x
  let (factor,cap) := m.annualFactorBPAndBudgetedCap.getD (0,0)
  let (used,other,refund,pending) := p.getD (0,0,0,0)
  let known := a && p.isSome
  let deductible := (unionAncillary y).map (·.2)
  let report := y.stillInEffect && y.calendarYear≥2026
  [baseLine known (used+other+refund+pending) ++
     missingEstimate (a && !known) "Confirm applicable budget legislation after May 1, 2024 and indexed limit",
   baseLine known (DRD.ratio factor 10000 m.paid),baseLine known (min m.paid cap),
   [clause known False (.rate factor 10000)] ++ baseLine known cap,
   taxLine ready "Intended annual revenue-loss ceiling" ++ baseLine ready 400000000,
   taxLine ready "Apply worker and organization tests",
   taxLine m.exemptRepresentationDemocraticIndependent "Bona fide labor organization",
   taxLine x.exempt23701a "Section 23701a",taxLine x.representsEmployeesInState "Bargains for California workers",
   taxLine x.validElection "Officer elections meet applicable law",
   taxLine x.freeOfEmployerInterferenceAndImproperSupport "Independent of employers",
   baseLine x.representedAndPays x.paidDuesOrEquivalent,taxLine a "Qualified individual",
   taxLine (x.representedAndPays && m.exemptRepresentationDemocraticIndependent) "Represented and paying dues",
   taxLine m.wagesWithheldOrQualifyingCareServices "Wage or service-provider test",
   taxLine x.withheldWages "Withholding wages",taxLine x.inHomeProvider "Qualifying in-home provider",
   taxLine x.waiverPersonalCare "Waiver personal care service provider",
   taxLine known "Exclude dues taken into account from other state credits or deductions" ++
     baseLine (known && deductible.isSome) (deductible.getD 0) ++
     missingEstimate (known && deductible.isNone) "Overlap exceeds otherwise eligible dues",
   baseLine known used ++ baseLine known other ++ baseLine known refund ++ baseLine known pending,
   taxLine ready "Measure credit under section 41",taxLine ready "Reduce union membership cost",
   taxLine ready "Measure number of returns and total claimed",
   taxLine report "Annual latest-year report to Legislature",taxLine report "Section 19542 exception"]

theorem annual_union_budget_changes_effect :
    memberClaim (duesExample .ordinary true) = some (0,0,0,0) ∧
    memberClaim (duesExample .unknown true) = none ∧
    memberClaim (duesExample (.specified 2000 100) false) = some (55,9,0,60) ∧
    memberClaim (duesExample (.specified 2000 100) true) = some (55,9,60,0) := by decide

def constructionDuties (p : Bool × FilmConstruction) : List EstimateLine :=
  let a := p.1
  let x := p.2
  let s := studioLabor x
  let wage := a && !x.whollyPublicWork
  let enforce := a && s.specialEnforcement.isSome
  let skill := a && s.contractorSkillDutyAtEveryTier
  [taxLine a "Certify wage and skill conditions to Commission" ++
     taxLine (a && s.satisfiesWorkAndCertificationTests) "Labor tests satisfied",
   taxLine (a && x.certifiedPublicOrPrevailing) "Wage certification",
   taxLine (a && x.whollyPublicWork) "Entire project covered by public work law",
   installmentLine wage (s.prevailingFloorOnNonpublicPart.getD 0),
   taxLine wage "All construction contracts must require prevailing wage",
   installmentLine wage (if x.approvedApprentice then x.apprenticeRate else x.ordinaryRate),
   taxUnless wage x.allCoveredWageArbitration "Maintain and open verified payroll records",
   taxLine enforce "18 months for Labor Commissioner assessment, review under 1742, worker and joint committee remedies" ++
     taxLine (enforce && x.assessmentIssued) "Contractor, subcontractor and wage surety liable for liquidated damages",
   taxLine (wage && x.allCoveredWageArbitration) "Payroll and enforcement exceptions for covered agreement",
   taxLine a "Certify skilled and trained workforce",taxLine a "Public Contract Code chapter 2.9 definition",
   taxLine skill "Apply workforce obligations",taxLine skill "Bind all tiers in each contract",
   taxLine skill "Every contractor must use skilled and trained workforce",
   taxLine (a && s.taxpayerTreatedAsAwardingBody) "Taxpayer is awarding body",
   taxLine (a && s.skillViolationSubjectTo2603) "Failure subject to 2603 assessment within 18 months paid to Enforcement Fund",
   taxLine (a && s.monthlyPublicCFCReports) "Monthly public compliance reports to Commission",
   taxLine (skill && x.allCoveredSkillArbitration) "Agreement exception to awarding-body, penalty and monthly report rules"]

theorem arbitration_preserves_skill (x : FilmConstruction) :
    (studioLabor { x with allCoveredSkillArbitration := true }).contractorSkillDutyAtEveryTier =
      x.certifiedSkilledWorkforce ∧
    (studioLabor { x with allCoveredSkillArbitration := true }).monthlyPublicCFCReports = false := by
  simp [studioLabor]

end TaxLaw.IncomeDeductionsLaw
