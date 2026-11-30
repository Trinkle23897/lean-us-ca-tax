import TaxLaw.AssessmentActivityFunding

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California (Date)

def firstAssessorProgram (q : CountyStaffBudget) : List Finding :=
  let active := annualStaffProgram q true
  let money := q.appropriation
  let fund := active && money > 0 && q.approved
  let large := active && 1 ≤ q.countyClass && q.countyClass ≤ 2
  let mid := active && 3 ≤ q.countyClass && q.countyClass ≤ 12
  let small := active && 13 ≤ q.countyClass && q.countyClass ≤ 58
  let spare := 2 - q.participantsClasses1And2
  let spareNext := 4+spare-q.participantsClasses3To12
  let rule := instructionIf active
  [rule "Legislative findings for state-county partnership.",
   rule "Recognize state education gains from equalization and timely assessment.",
   countIf active 9 ++ rule "Competitive three-year pilot.",
   amountIf active (schoolGainAssessed q) ++ instructionIf (active && pilotBenchmark q) "Improved valuations and education gains meet General Fund benchmark.",
   rule "Finance administers 2014–17 pilot.",
   amountIf active money ++ rule "Awards require appropriation.",
   amountIf fund q.receipt ++ instructionIf fund "Required annual match equals award.",
   reviewIf (fund && !q.supplementalOnly) "Supplement staffing and funding measured June 30, 2014 unless Finance authorizes other base.",
   instructionIf fund "Count program costs under both provisions.",
   instructionIf fund "Include for section 75.60 actual costs.",
   instructionIf fund "Include for section 95.3 administrative costs.",
   amountIf fund (q.receipt+q.matching),
   amountIf fund q.receipt,
   amountIf fund q.matching,
   rule "Any county may apply within class limits.",
   countIf large 2,
   shareIf large (25*money) 100 ++ amountIf large 1875000 ++ instructionIf large "Annual eligible minimum percentage subject to dollar ceiling.",
   countIf (active && spare > 0) spare ++ instructionIf (active && spare > 0) "May extend middle group by unfilled places. Add remaining funds for equal distribution there.",
   countIf mid (4+spare),
   shareIf mid (11*money) 100 ++ amountIf mid 825000 ++ instructionIf mid "Annual minimum percentage subject to dollar ceiling.",
   countIf (active && spareNext > 0) spareNext ++ instructionIf (active && spareNext > 0) "Unfilled middle group places may pass to last group if authorized. Add remaining funds for equal distribution there.",
   countIf small (3+spareNext),
   shareIf small (2*money) 100 ++ amountIf small 150000 ++ instructionIf small "Annual minimum percentage subject to dollar ceiling.",
   rule "Use latest January Finance demographic population estimate.",
   dateIf active ⟨2014,9,15⟩,
   instructionIf (active && q.boardMatchingResolution) "Send Finance board resolution for annual dollar match.",
   rule "Submit prescribed application with three years of separate task estimates and 2013–14 baselines." ++ instructionIf (active && q.submitted.stamp > 20140915) "Finance may reject late application.",
   countIf active q.proposedAdditionalStaff]

def pilotTaskApplication (q : CountyStaffBudget) (which : AssessorActivity) : List Finding :=
  let work := q.work
  let showRow := annualStaffProgram q true && work.task == which
  let phase := which == .addition || which == .discovery
  let appeals := which == .appeal
  [balanceIf (showRow && !appeals) work.estimatedByFundedStaff.rollChangeOrRetained ++
     countIf (showRow && appeals) work.estimatedByFundedStaff.completed,
   balanceIf showRow work.baseYear.rollChangeOrRetained,
   taskNumbers showRow work.backlogOrMissed ++ countIf (showRow && phase) work.expectedHandledPerMonth ++
     instructionIf (showRow && appeals) "Missed responses from staffing shortages and lost value." ++
     instructionIf (showRow && (which == .accountAudit || which == .discovery))
       "Estimate additional changed assessments and value."]

def pilotUseAndReview (q : CountyStaffBudget) : List Finding :=
  let active := annualStaffProgram q true
  let funded := active && q.approved && q.appropriation > 0
  let rule := instructionIf funded
  let w := q.work
  let has := fun (task : AssessorActivity) => funded && w.task == task
  let report := fun (task : AssessorActivity) => taskNumbers (has task) w.grantStaff
  let failure := !pilotBenchmark q && !q.viableRemedialPlan
  let cancel := funded && (failure || q.unauthorizedSpending || q.adverseInterestFinding)
  [amountIf active q.plannedSpaceAndSuppliesState ++ amountIf active q.plannedSpaceAndSuppliesLocal,
   dateIf active ⟨2014,10,15⟩ ++ dateIf funded ⟨q.year,10,22⟩ ++ instructionIf active "Select on application strength, notify and direct Controller to remit.",
   instructionIf active "Consider representative coverage beyond revenue potential.",
   rule "Limit spending to authorized activities and specifically authorized related purposes.",
   rule "Pay salary and benefits for staff hired or funded after approval.",
   instructionIf (has .addition) "Assess and enroll newly constructed real property.",
   instructionIf (has .transfer) "Reassess transferred real property.",
   instructionIf (has .supplement) "Process supplemental assessments.",
   instructionIf (has .modification) "Reassess modified real property.",
   instructionIf (has .escape) "Assess escaped real and personal property under section 531.",
   instructionIf (has .restoration) "Restore reduced valuations to current market value.",
   instructionIf (has .appeal) "Respond to assessment appeals under section 1601.",
   instructionIf (has .accountAudit) "Conduct sections 469 and 470 tax audits.",
   instructionIf (has .discovery) "Identify previously unassessed real or personal property.",
   rule "Procure space for hired staff.",
   rule "Procure supplies and related items for hired staff.",
   instructionIf (funded && eligibleTechnology q true) "Technology for activities A–G allowed." ++ instructionIf (funded && q.ordinaryComputingDevice && !q.extraAuthorityFromFinance) "Exclude desktop, portable and tablet computers and mobile phones.",
   dateIf funded ⟨q.year+1,4,15⟩,
   amountIf funded q.matching,
   rule "Give Finance activity status and next-year benchmark plan.",
   dateIf (funded && q.year < 2016) ⟨q.year+1,9,15⟩ ++ rule "Report each September 15 while program operates.",
   amountIf funded q.matching,
   instructionIf (insufficientAssessmentMatch q true) "Director must terminate participation immediately.",
   countIf funded q.fullyFundedStaff,
   report .addition ++ techNotes (has .addition) w,
   report .transfer ++ techNotes (has .transfer) w,
   report .supplement ++ techNotes (has .supplement) w,
   report .modification ++ techNotes (has .modification) w,
   report .escape ++ techNotes (has .escape) w,
   report .restoration ++ techNotes (has .restoration) w,
   report .appeal ++ instructionIf (has .appeal) "Count responses when board did not reduce to claimed value. Report retained value.",
   report .accountAudit,
   report .discovery,
   rule "Finance reviews annually." ++ instructionIf cancel "Director may terminate after thirty days' notice to Joint Legislative Budget Committee.",
   instructionIf (funded && failure) "Missed benchmarks without viable remedy.",
   instructionIf (funded && q.unauthorizedSpending) "Unauthorized spending.",
   instructionIf (funded && q.adverseInterestFinding) "Adverse fiscal or policy interest.",
   rule "Supply requested supporting material for April report.",
   dateIf funded ⟨2017,5,8⟩ ++ rule "Finance reports to Joint Legislative Budget Committee for each county and year.",
   balanceIf (has .addition) w.grantStaff.rollChangeOrRetained ++ techNotes (has .addition) w,
   balanceIf (has .transfer) w.grantStaff.rollChangeOrRetained ++ techNotes (has .transfer) w,
   balanceIf (has .supplement) w.grantStaff.rollChangeOrRetained ++ techNotes (has .supplement) w,
   balanceIf (has .modification) w.grantStaff.rollChangeOrRetained ++ techNotes (has .modification) w,
   balanceIf (has .escape) w.grantStaff.rollChangeOrRetained ++ techNotes (has .escape) w,
   balanceIf (has .restoration) w.grantStaff.rollChangeOrRetained ++ techNotes (has .restoration) w,
   report .appeal,
   balanceIf (has .accountAudit) w.grantStaff.rollChangeOrRetained ++ techNotes (has .accountAudit) w,
   balanceIf (has .discovery) w.grantStaff.rollChangeOrRetained ++ techNotes (has .discovery) w,
   amountIf funded q.countywideTaxFromAddedValue,
   amountIf funded q.countywideTaxFromAppeals,
   amountIf funded (schoolGainAssessed q),
   amountIf funded q.k12Revenue,
   amountIf funded q.collegeRevenue,
   amountIf funded q.countyEducationRevenue,
   instructionIf (funded && pilotBenchmark q) "Meets criterion." ++ instructionIf (funded && !pilotBenchmark q) "Below criterion." ++ rule "Recommend continuation, expansion or 2017–18 termination.",
   instructionIf active "Finance exempt from Administrative Procedure Act for these duties."]

def partnershipGrantConditions (q : CountyStaffBudget) : List Finding :=
  List.flatten [firstAssessorProgram q,
    pilotTaskApplication q .addition,
    pilotTaskApplication q .transfer,
    pilotTaskApplication q .supplement,
    pilotTaskApplication q .modification,
    pilotTaskApplication q .escape,
    pilotTaskApplication q .restoration,
    pilotTaskApplication q .appeal,
    pilotTaskApplication q .accountAudit,
    pilotTaskApplication q .discovery,
    pilotUseAndReview q]
end TaxLaw.CorporateEarningsLaw
