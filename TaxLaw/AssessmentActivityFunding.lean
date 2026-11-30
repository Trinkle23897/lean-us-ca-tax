import TaxLaw.CountyAgencyShares
import TaxLaw.AssessorsGrants

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California (Date)
open California.Statute (plusDays)

inductive AssessorActivity where
  | addition | transfer | supplement | modification | escape | restoration | appeal | accountAudit | discovery
  deriving Repr, ToJson, FromJson, DecidableEq

structure WorkMeasure where
  completed : Nat
  rollChangeOrRetained : Int
  deriving Repr, ToJson, FromJson

-- Annual observation for a selected activity. For appeals, count successes
-- where the appeal board did not reduce value to the appellant's figure.
structure AssessorWork where
  task : AssessorActivity
  baseYear : WorkMeasure
  estimatedByFundedStaff : WorkMeasure
  backlogOrMissed : WorkMeasure
  expectedHandledPerMonth : Nat
  total : WorkMeasure
  grantStaff : WorkMeasure
  technology : Option WorkMeasure
  previousYearTotalChange : Int
  previousYearGrantChange : Int
  deriving Repr, ToJson, FromJson

structure CountyStaffBudget where
  year : Nat
  appropriation : Nat
  receipt : Nat
  matching : Nat
  supplementalOnly : Bool
  approved : Bool
  correctionOrder : Option Date
  countyClass : Nat
  participantsClasses1And2 : Nat
  participantsClasses3To12 : Nat
  submitted : Date
  boardMatchingResolution : Bool
  staffBeforeProgram : Nat
  proposedAdditionalStaff : Nat
  employedStaff : Nat
  fullyFundedStaff : Nat
  baseValue : Nat
  priorValue : Nat
  assessedValue : Nat
  plannedSpaceAndSuppliesState : Nat
  plannedSpaceAndSuppliesLocal : Nat
  technologyForCoveredTask : Bool
  ordinaryComputingDevice : Bool
  extraAuthorityFromFinance : Bool
  countywideTaxFromAddedValue : Nat
  countywideTaxFromAppeals : Nat
  k12Revenue : Nat
  collegeRevenue : Nat
  countyEducationRevenue : Nat
  equalizationImproved : Bool
  generalFundSpent : Nat
  viableRemedialPlan : Bool
  unauthorizedSpending : Bool
  adverseInterestFinding : Bool
  work : AssessorWork
  deriving Repr, ToJson, FromJson

def annualStaffProgram (q : CountyStaffBudget) (pilot : Bool) :=
  if pilot then 2014 ≤ q.year && q.year ≤ 2016 else 2018 ≤ q.year && q.year ≤ 2020

def insufficientAssessmentMatch (q : CountyStaffBudget) (pilot : Bool) :=
  annualStaffProgram q pilot && q.approved &&
    (if pilot then q.matching else 2*q.matching) < q.receipt

def schoolGainAssessed (q : CountyStaffBudget) :=
  q.k12Revenue + q.collegeRevenue + q.countyEducationRevenue

def pilotBenchmark (q : CountyStaffBudget) :=
  q.equalizationImproved && schoolGainAssessed q >= q.generalFundSpent

def taskNumbers (yes : Bool) (z : WorkMeasure) :=
  countIf yes z.completed ++ balanceIf yes z.rollChangeOrRetained

def techNotes (yes : Bool) (w : AssessorWork) :=
  taskNumbers (yes && w.technology.isSome) (w.technology.getD ⟨0,0⟩)

def eligibleTechnology (q : CountyStaffBudget) (pilot : Bool) :=
  q.technologyForCoveredTask && q.work.task != .accountAudit &&
    (if pilot then q.work.task != .discovery && (!q.ordinaryComputingDevice || q.extraAuthorityFromFinance)
     else q.work.task != .appeal)

def generalAssessorNumbers (pilot : Bool) : CountyStaffBudget :=
  let y := if pilot then 2014 else 2018
  ⟨y,7500000,825000,412500,true,true,some ⟨y+1,9,8⟩,7,1,5,⟨y,8,30⟩,true,
    105,6,107,5,30000000000,30000000000,30400000000,20000,5000,
    true,false,false,1584000,220000,600000,180000,45000,true,825000,true,false,false,
    ⟨.discovery,⟨60,18000000⟩,⟨45,16600000⟩,⟨80,22000000⟩,4,
     ⟨140,38000000⟩,⟨53,17800000⟩,some ⟨52,11000000⟩,18000000,0⟩⟩

theorem second_program_halves_matching_requirement :
    insufficientAssessmentMatch (generalAssessorNumbers true) true = true ∧
    insufficientAssessmentMatch (generalAssessorNumbers false) false = false ∧
    insufficientAssessmentMatch {generalAssessorNumbers false with matching := 412499} false = true := by
  decide +kernel

theorem covered_technology_tasks_change_by_program :
    eligibleTechnology (generalAssessorNumbers true) true = false ∧
    eligibleTechnology (generalAssessorNumbers false) false = true ∧
    pilotBenchmark (generalAssessorNumbers true) = true := by decide +kernel
end TaxLaw.CorporateEarningsLaw
