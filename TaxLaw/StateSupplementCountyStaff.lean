import TaxLaw.AssessmentActivityFunding

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California (Date)
open California.Statute (plusDays)

def staffFundingProgram (q : CountyStaffBudget) : List Finding :=
  let active := annualStaffProgram q false
  let entered := active && q.approved
  let funded := entered && q.appropriation > 0
  let deficit := insufficientAssessmentMatch q false
  let rule := instructionIf funded
  let has := fun (task : AssessorActivity) => funded && q.work.task == task
  [instructionIf active "Assist fair, accurate and expeditious assessment.",
   instructionIf active "Finance administers state supplementation 2018–21.",
   amountIf active q.appropriation ++ instructionIf active "Annual appropriation required.",
   shareIf entered q.receipt 2 ++ instructionIf entered "Required local match each funded year.",
   amountIf deficit q.receipt ++ optionalDate (if deficit then q.correctionOrder.map (plusDays 30) else none) ++ instructionIf deficit "Return all program funds received for deficient year to Controller upon order.",
   reviewIf (entered && !q.supplementalOnly) "Program funds must supplement existing funding and staffing.",
   shareIf active (15*q.appropriation) 100 ++ reviewIf (entered && 100*q.receipt > 15*q.appropriation) "Award exceeds annual single county ceiling.",
   rule "Spend solely for authorized purposes.",
   rule "Pay staff salary and benefits for listed activities.",
   instructionIf (has .addition) "Assess and enroll newly constructed real property.",
   instructionIf (has .transfer) "Reassess transferred real property.",
   instructionIf (has .supplement) "Process supplemental assessments.",
   instructionIf (has .modification) "Reassess modified real property.",
   instructionIf (has .escape) "Assess escaped real and personal property under section 531.",
   instructionIf (has .restoration) "Restore reduced valuations to current market value.",
   instructionIf (has .discovery) "Identify previously unassessed real or personal property.",
   instructionIf (has .appeal) "Respond to assessment appeals under section 1601.",
   instructionIf (has .accountAudit) "Conduct sections 469 and 470 tax audits.",
   rule "Provide office space for hired staff.",
   rule "Procure supplies and related items for hired staff.",
   instructionIf (funded && eligibleTechnology q false) "Permit systems and software increasing efficiency of activities A–G.",
   dateIf active ⟨2018,9,1⟩,
   instructionIf (active && q.boardMatchingResolution) "Transmit county matching resolution to Finance.",
   instructionIf active "Submit prescribed application with annual plans by activity." ++ instructionIf (active && q.submitted.stamp > 20180901) "Finance may reject late application.",
   countIf active q.staffBeforeProgram ++ instructionIf active "Permanent 2017–18 positions per board workload report.",
   countIf active q.proposedAdditionalStaff,
   amountIf active q.baseValue]

def newTaskApplication (q : CountyStaffBudget) (which : AssessorActivity) : List Finding :=
  let w := q.work
  let showRow := annualStaffProgram q false && w.task == which
  let estimate := w.estimatedByFundedStaff
  [balanceIf showRow estimate.rollChangeOrRetained,
   countIf showRow w.baseYear.completed ++ countIf showRow estimate.completed,
   balanceIf showRow w.baseYear.rollChangeOrRetained]

def staffAppealsEstimate (q : CountyStaffBudget) : List Finding :=
  let w := q.work
  let showRow := annualStaffProgram q false && w.task == .appeal
  [countIf showRow w.estimatedByFundedStaff.completed,
   countIf showRow w.baseYear.completed,
   balanceIf showRow w.baseYear.rollChangeOrRetained,
   balanceIf showRow w.estimatedByFundedStaff.rollChangeOrRetained]

def staffAndBudgetReport (q : CountyStaffBudget) : List Finding :=
  let active := annualStaffProgram q false
  let funded := active && q.appropriation > 0 && q.approved
  let w := q.work
  let tech := eligibleTechnology q false
  let has := fun (task : AssessorActivity) => funded && w.task == task
  let rule := instructionIf funded
  [instructionIf (active && tech) "Project IT-supported task counts and added value for each year.",
   amountIf active q.plannedSpaceAndSuppliesState ++ amountIf active q.plannedSpaceAndSuppliesLocal,
   dateIf active ⟨2018,10,1⟩ ++ dateIf funded (if q.year == 2018 then ⟨2018,10,10⟩ else ⟨q.year,9,1⟩) ++ instructionIf active "Notify selection. Order Controller payment by applicable date.",
   dateIf (funded && q.year < 2020) ⟨q.year+1,8,10⟩ ++ rule "Send prior-year reports each August 10 during authorized years.",
   amountIf funded q.matching,
   countIf funded q.employedStaff,
   countIf funded q.fullyFundedStaff,
   amountIf funded q.assessedValue,
   taskNumbers (has .addition) w.total,
   taskNumbers (has .addition) w.grantStaff,
   taskNumbers (has .transfer) w.total,
   taskNumbers (has .transfer) w.grantStaff,
   taskNumbers (has .supplement) w.total,
   taskNumbers (has .supplement) w.grantStaff,
   taskNumbers (has .modification) w.total,
   taskNumbers (has .modification) w.grantStaff,
   taskNumbers (has .escape) w.total,
   taskNumbers (has .escape) w.grantStaff,
   taskNumbers (has .restoration) w.total,
   taskNumbers (has .restoration) w.grantStaff,
   taskNumbers (has .discovery) w.total,
   taskNumbers (has .discovery) w.grantStaff,
   taskNumbers (has .appeal) w.total ++ instructionIf (has .appeal) "Count where board did not reduce to requested value. Report retained value.",
   taskNumbers (has .appeal) w.grantStaff,
   taskNumbers (has .accountAudit) w.total,
   taskNumbers (has .accountAudit) w.grantStaff,
   techNotes (funded && tech) w,
   rule "Supply any additional Finance clarification.",
   dateIf funded ⟨2022,3,1⟩ ++ rule "Finance reports by funded year and county to Joint Legislative Budget Committee.",
   amountIf funded q.assessedValue ++ balanceIf funded ((q.assessedValue:Int) - q.priorValue),
   balanceIf funded w.total.rollChangeOrRetained,
   balanceIf funded w.grantStaff.rollChangeOrRetained,
   balanceIf funded (w.total.rollChangeOrRetained-w.previousYearTotalChange) ++ balanceIf funded (w.grantStaff.rollChangeOrRetained-w.previousYearGrantChange),
   techNotes funded w,
   amountIf funded q.countywideTaxFromAddedValue,
   amountIf funded (schoolGainAssessed q),
   amountIf funded q.k12Revenue,
   amountIf funded q.collegeRevenue,
   amountIf funded q.countyEducationRevenue,
   rule "Determine assessed-value increases attributable to program compared to absence of funding.",
   instructionIf active "Finance exempt from Administrative Procedure Act for statutory duties."]

def staffSupplementGrant (q : CountyStaffBudget) : List Finding :=
  List.flatten [staffFundingProgram q,
    newTaskApplication q .addition,
    newTaskApplication q .transfer,
    newTaskApplication q .supplement,
    newTaskApplication q .modification,
    newTaskApplication q .escape,
    newTaskApplication q .restoration,
    newTaskApplication q .discovery,
    staffAppealsEstimate q,
    newTaskApplication q .accountAudit,
    staffAndBudgetReport q]
end TaxLaw.CorporateEarningsLaw
