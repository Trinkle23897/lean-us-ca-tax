import TaxLaw.ReviewFederalBasics
import TaxLaw.AgencyAuditAndAwards

namespace TaxLaw.ReviewFederal
open Lean ReviewEvidence CodeConstructionLaw
open California (Date)

open BusinessCreditsLaw (ComplianceReport reportedClosed)

inductive EnforcementDuty where
  | internalRevenueCriminal | otherRevenueCriminalTreasuryResponsibility
  | delegatedToIRS | other
  deriving Repr, ToJson, FromJson, DecidableEq

structure Investigator where
  intelligenceDivisionCriminalInvestigator : Bool
  assignedBySecretary : EnforcementDuty
  performingDuties : Bool
  federalWarrantSubpoenaOrSummons : Bool
  revenueOffenseInPresence : Bool
  revenueFelony : Bool
  reasonableGroundsAsToPerson : Bool
  propertyForfeitableUnderRevenueLaw : Bool
  deriving Repr, ToJson, FromJson

def empowered (i : Investigator) :=
  i.intelligenceDivisionCriminalInvestigator && i.assignedBySecretary != .other && i.performingDuties

def authority7608 (i : Investigator) :=
  let duties := empowered i
  (duties && i.federalWarrantSubpoenaOrSummons,
   duties && (i.revenueOffenseInPresence || (i.revenueFelony && i.reasonableGroundsAsToPerson)),
   duties && i.propertyForfeitableUnderRevenueLaw)

def officerExample : Investigator := ⟨true,.internalRevenueCriminal,true,true,false,false,false,false⟩

def investigatorAuthority : Rule :=
  follow "Office, assigned statutory duty and facts supporting each legal authority"
    (fun i =>
      let (process,arrest,seizure) := authority7608 i
      [test "Officer covered by §7608(b)" (empowered i),
       whenTrue process (.right "Serve federal process and execute warrants under §7608(b)(2)(A)"),
       whenTrue arrest (.right "Statutory authority under §7608(b)(2)(B)"),
       whenTrue seizure (.right "Property authority under §7608(b)(2)(C)")])
    officerExample

theorem powers_limited_to_assigned_duty (i : Investigator) (h : i.performingDuties = false) :
    authority7608 i = (false,false,false) := by simp [authority7608, empowered, h]

inductive Certifier where
  | commissioner | designatedDeputy | designatedAssistant | other
  deriving Repr, ToJson, FromJson, DecidableEq

inductive OfficialExpense where
  | purchasePropertyBuildingOrFacilities | leaseSpace | other
  deriving Repr, ToJson, FromJson, DecidableEq

structure InvestigativeExpense where
  irsUndercoverOperation : Bool
  necessaryForDetectionAndProsecution : Bool
  enforcement : EnforcementDuty
  certifier : Certifier
  writtenCertificationOfNecessityForExpense : Bool
  authorizedIRSAppropriation : Bool
  expense : OfficialExpense
  withinStatesDCTerritoriesOrPossessions : Bool
  deriving Repr, ToJson, FromJson

def exception7608 (e : InvestigativeExpense) :=
  e.irsUndercoverOperation && e.necessaryForDetectionAndProsecution && e.enforcement != .other &&
    e.certifier != .other && e.writtenCertificationOfNecessityForExpense &&
    e.authorizedIRSAppropriation && e.expense != .other && e.withinStatesDCTerritoriesOrPossessions

def waivedRequirements := [
  "31 USC §§1341,3324", "41 USC §§6301(a),(b)(1)–(3),6306", "41 USC chapter 45",
  "40 USC §8141", "41 USC §3901"]

def expenseExample : InvestigativeExpense :=
  ⟨true,true,.delegatedToIRS,.designatedDeputy,true,true,.leaseSpace,true⟩

def purchaseException : Rule :=
  follow "Purpose, certification, location, procurement type and appropriation"
    (fun x => [test "§7608(c)(1)(A)(i) applies to this expense" (exception7608 x)] ++
      waivedRequirements.map fun requirement => whenTrue (exception7608 x)
        (.right ("Use authorized sums for this procurement without regard to " ++ requirement)))
    expenseExample

theorem location_and_written_certification :
    exception7608 expenseExample ∧
    exception7608 {expenseExample with withinStatesDCTerritoriesOrPossessions := false} = false ∧
    exception7608 {expenseExample with writtenCertificationOfNecessityForExpense := false} = false :=
  by decide +kernel

structure AgencyReport where
  operation : ComplianceReport
  annualPeriodStart : Date
  describedInDetail : Bool
  potentialViolationDescribed : Bool
  grandJuryStatusDisclosed : Bool
  resultsIncluded : Bool
  criminalProceedingResultsIncluded : Bool
  deriving Repr, ToJson, FromJson

def annualDescription (x : AgencyReport) : Option Bool := do
  let op := x.operation
  guard (x.annualPeriodStart.valid && op.began.valid)
  guard ([op.activitiesDone,op.proceedingsDone].all (fun stop =>
    stop.all (fun d => d.valid && op.began.stamp ≤ d.stamp)))
  let endExclusive := Procedure.months x.annualPeriodStart 12
  return op.began.stamp < endExclusive.stamp &&
    (reportedClosed op).all (fun d => x.annualPeriodStart.stamp ≤ d.stamp)

def descriptionTerms (x : AgencyReport) : Findings :=
  withFact "Reporting period and chronology of the IRS operation" (annualDescription x) fun included =>
    [test "Pending at period end or closed during reporting year" included,
     whenTrue included (.duty "Annual report to Congress details operation, potential violation and grand jury status"),
     whenTrue included (.duty "Give results including criminal proceeding results"),
     whenTrue included (.finding "Description components present"
       (x.describedInDetail && x.potentialViolationDescribed && x.grandJuryStatusDisclosed)),
     whenTrue included (.finding "Results components present"
       (x.resultsIncluded && x.criminalProceedingResultsIncluded))]

def agencyExample : AgencyReport :=
  ⟨⟨.specialCriminal,true,true,false,true,true,60000,49000,300,220,
      ⟨2024,1,1⟩,some ⟨2025,3,15⟩,some ⟨2024,12,31⟩⟩,⟨2025,1,1⟩,true,true,false,true,true⟩
def annualAgencyReport : Rule := follow "Congressional reporting period and fields included"
  descriptionTerms agencyExample

theorem annual_report_reaches_nonexempt_operations :
    annualDescription agencyExample = some true ∧
    annualDescription {agencyExample with annualPeriodStart := ⟨2025,3,16⟩} = some false ∧
    annualDescription {agencyExample with
      operation := {agencyExample.operation with proceedingsDone := none}} = some true :=
  by decide +kernel

inductive CivilServiceAuthority where
  | president | congressOrMembers | uniformedServiceMember | employee
  | governmentCorporationHead | designatedAdjutantGeneral | other
  deriving Repr, ToJson, FromJson, DecidableEq

inductive FederalPosition where
  | officer
  | ordinary (civilServiceAppointedBy : CivilServiceAuthority) (performsFederalFunction : Bool)
      (supervisedBy : CivilServiceAuthority)
  | listedNavalAcademyShop (since : Date) (uninterrupted : Bool)
  | postalServiceOrPostalRegulatoryCommission
  | inactiveOrTrainingReservistSolelyInThatCapacity
  | other
  deriving Repr, ToJson, FromJson

def employee2105 : FederalPosition → Bool
  | .officer => true
  | .ordinary appointed federal supervisor => appointed != .other && federal && supervisor != .other
  | .listedNavalAcademyShop d continued => d.valid && d.stamp < 19961001 && continued
  | _ => false

def auditEmployee : Rule :=
  follow "Position, appointing authority acting officially, federal function and supervision"
    (fun x => [test "Employee under 5 USC §2105 for purposes of §7608(c)(4)" (employee2105 x)])
    (.ordinary .employee true .employee)

theorem effective_supervision_and_grandfathering :
    employee2105 (.ordinary .employee true .other) = false ∧
    employee2105 (.listedNavalAcademyShop ⟨1996,9,30⟩ true) ∧
    employee2105 (.listedNavalAcademyShop ⟨1996,10,1⟩ true) = false := by decide +kernel

end TaxLaw.ReviewFederal
