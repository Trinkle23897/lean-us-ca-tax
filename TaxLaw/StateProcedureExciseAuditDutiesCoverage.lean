import TaxLaw.StateProcedureExciseAuditDutiesRules
namespace TaxLaw.StateProcedureExciseAuditDutiesLaw
open Lean
open TaxLaw.StateProcedureLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def exciseAuditDutiesCode : ExciseAuditDutiesQuestion → Code
  | .ca30457x2 .. => .ca30457x2
  | .ca9259x2 .. => .ca9259x2
  | .ca32458x2 .. => .ca32458x2
  | .ca8258x2 .. => .ca8258x2
  | .ca41133x2 .. => .ca41133x2
  | .ca43507x2 .. => .ca43507x2
  | .ca45855x6x2 .. => .ca45855x6x2
  | .ca46607x2 .. => .ca46607x2
  | .ca50155x6x2 .. => .ca50155x6x2
  | .ca55306x2 .. => .ca55306x2
  | .ca60611x2 .. => .ca60611x2

theorem exciseAuditDuties_every_paragraph (x : ExciseAuditDutiesQuestion) :
    coveredRows (exciseAuditDutiesPlan x) (exciseAuditDutiesCode x).words ∧
    consequence ⟨exciseAuditDutiesCode x,some true,.exciseAuditDuties x⟩ = .effect (.exciseAuditDuties (decidePlan (exciseAuditDutiesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def exciseInspectionCode : ExciseInspectionQuestion → Code
  | .ca30457x3 .. => .ca30457x3
  | .ca9259x3 .. => .ca9259x3
  | .ca32458x3 .. => .ca32458x3
  | .ca43507x3 .. => .ca43507x3
  | .ca45855x6x3 .. => .ca45855x6x3
  | .ca46607x3 .. => .ca46607x3
  | .ca50155x6x3 .. => .ca50155x6x3
  | .ca55306x3 .. => .ca55306x3
  | .ca41133x3 .. => .ca41133x3
  | .ca60611x3 .. => .ca60611x3
  | .ca8258x3 .. => .ca8258x3

theorem exciseInspection_every_paragraph (x : ExciseInspectionQuestion) :
    coveredRows (exciseInspectionPlan x) (exciseInspectionCode x).words ∧
    consequence ⟨exciseInspectionCode x,some true,.exciseInspection x⟩ = .effect (.exciseInspection (decidePlan (exciseInspectionPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def exciseAuditBillCode : ExciseAuditBillQuestion → Code
  | .ca30457x4 .. => .ca30457x4
  | .ca32458x4 .. => .ca32458x4
  | .ca43507x4 .. => .ca43507x4
  | .ca45855x6x4 .. => .ca45855x6x4
  | .ca46607x4 .. => .ca46607x4
  | .ca50155x6x4 .. => .ca50155x6x4
  | .ca55306x4 .. => .ca55306x4
  | .ca60611x4 .. => .ca60611x4
  | .ca8258x4 .. => .ca8258x4
  | .ca9259x4 .. => .ca9259x4
  | .ca41133x4 .. => .ca41133x4

theorem exciseAuditBill_every_paragraph (x : ExciseAuditBillQuestion) :
    coveredRows (exciseAuditBillPlan x) (exciseAuditBillCode x).words ∧
    consequence ⟨exciseAuditBillCode x,some true,.exciseAuditBill x⟩ = .effect (.exciseAuditBill (decidePlan (exciseAuditBillPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def safeguardScopeCode : SafeguardScopeQuestion → Code
  | .ca30458 .. => .ca30458
  | .ca32460 .. => .ca32460
  | .ca40200 .. => .ca40200
  | .ca41160 .. => .ca41160
  | .ca43511 .. => .ca43511
  | .ca45856 .. => .ca45856
  | .ca46611 .. => .ca46611
  | .ca50156 .. => .ca50156
  | .ca55321 .. => .ca55321
  | .ca60621 .. => .ca60621
  | .ca8260 .. => .ca8260
  | .ca9260 .. => .ca9260
  | .ca21003 .. => .ca21003

theorem safeguardScope_every_paragraph (x : SafeguardScopeQuestion) :
    coveredRows (safeguardScopePlan x) (safeguardScopeCode x).words ∧
    consequence ⟨safeguardScopeCode x,some true,.safeguardScope x⟩ = .effect (.safeguardScope (decidePlan (safeguardScopePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def safeguardStayCode : SafeguardStayQuestion → Code
  | .ca30458x1 .. => .ca30458x1
  | .ca32461 .. => .ca32461
  | .ca40201 .. => .ca40201
  | .ca43512 .. => .ca43512
  | .ca45857 .. => .ca45857
  | .ca46612 .. => .ca46612
  | .ca50156x1 .. => .ca50156x1
  | .ca55322 .. => .ca55322
  | .ca60622 .. => .ca60622
  | .ca8261 .. => .ca8261
  | .ca9261 .. => .ca9261
  | .ca41161 .. => .ca41161

theorem safeguardStay_every_paragraph (x : SafeguardStayQuestion) :
    coveredRows (safeguardStayPlan x) (safeguardStayCode x).words ∧
    consequence ⟨safeguardStayCode x,some true,.safeguardStay x⟩ = .effect (.safeguardStay (decidePlan (safeguardStayPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def payerHearingCode : PayerHearingQuestion → Code
  | .ca30458x3 .. => .ca30458x3
  | .ca32463 .. => .ca32463
  | .ca40203 .. => .ca40203
  | .ca41163 .. => .ca41163
  | .ca43514 .. => .ca43514
  | .ca45859 .. => .ca45859
  | .ca46614 .. => .ca46614
  | .ca50156x3 .. => .ca50156x3
  | .ca55324 .. => .ca55324
  | .ca60624 .. => .ca60624
  | .ca8263 .. => .ca8263
  | .ca9263 .. => .ca9263

theorem payerHearing_every_paragraph (x : PayerHearingQuestion) :
    coveredRows (payerHearingPlan x) (payerHearingCode x).words ∧
    consequence ⟨payerHearingCode x,some true,.payerHearing x⟩ = .effect (.payerHearing (decidePlan (payerHearingPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def staffRevenueGoalsCode : StaffRevenueGoalsQuestion → Code
  | .ca30458x5 .. => .ca30458x5
  | .ca32465 .. => .ca32465
  | .ca40205 .. => .ca40205
  | .ca43516 .. => .ca43516
  | .ca45861 .. => .ca45861
  | .ca50156x5 .. => .ca50156x5
  | .ca60626 .. => .ca60626
  | .ca8265 .. => .ca8265
  | .ca9265 .. => .ca9265
  | .ca41165 .. => .ca41165
  | .ca46616 .. => .ca46616
  | .ca55326 .. => .ca55326
  | .ca21008 .. => .ca21008

theorem staffRevenueGoals_every_paragraph (x : StaffRevenueGoalsQuestion) :
    coveredRows (staffRevenueGoalsPlan x) (staffRevenueGoalsCode x).words ∧
    consequence ⟨staffRevenueGoalsCode x,some true,.staffRevenueGoals x⟩ = .effect (.staffRevenueGoals (decidePlan (staffRevenueGoalsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def staffContactCode : StaffContactQuestion → Code
  | .ca30458x6 .. => .ca30458x6
  | .ca32466 .. => .ca32466
  | .ca40206 .. => .ca40206
  | .ca43517 .. => .ca43517
  | .ca45862 .. => .ca45862
  | .ca46617 .. => .ca46617
  | .ca50156x6 .. => .ca50156x6
  | .ca55327 .. => .ca55327
  | .ca60627 .. => .ca60627
  | .ca8266 .. => .ca8266
  | .ca9266 .. => .ca9266
  | .ca41166 .. => .ca41166
  | .ca21009 .. => .ca21009

theorem staffContact_every_paragraph (x : StaffContactQuestion) :
    coveredRows (staffContactPlan x) (staffContactCode x).words ∧
    consequence ⟨staffContactCode x,some true,.staffContact x⟩ = .effect (.staffContact (decidePlan (staffContactPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def overdueReviewsCode : OverdueReviewsQuestion → Code
  | .ca30458x7 .. => .ca30458x7
  | .ca32467 .. => .ca32467
  | .ca60628 .. => .ca60628
  | .ca8267 .. => .ca8267
  | .ca40207 .. => .ca40207
  | .ca41167 .. => .ca41167
  | .ca55328 .. => .ca55328
  | .ca9267 .. => .ca9267
  | .ca43518 .. => .ca43518
  | .ca45863 .. => .ca45863
  | .ca46618 .. => .ca46618
  | .ca50156x7 .. => .ca50156x7
  | .ca21010 .. => .ca21010

theorem overdueReviews_every_paragraph (x : OverdueReviewsQuestion) :
    coveredRows (overdueReviewsPlan x) (overdueReviewsCode x).words ∧
    consequence ⟨overdueReviewsCode x,some true,.overdueReviews x⟩ = .effect (.overdueReviews (decidePlan (overdueReviewsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .ca30457x2 => interpretationOf library exciseAuditDutiesCode exciseAuditDutiesPlan
      .exciseAuditDuties .exciseAuditDuties exciseAuditDuties_every_paragraph (.ca30457x2 (exampleAudit scope30457))
  | .ca9259x2 => interpretationOf library exciseAuditDutiesCode exciseAuditDutiesPlan
      .exciseAuditDuties .exciseAuditDuties exciseAuditDuties_every_paragraph (.ca9259x2 (exampleAudit scope9259))
  | .ca32458x2 => interpretationOf library exciseAuditDutiesCode exciseAuditDutiesPlan
      .exciseAuditDuties .exciseAuditDuties exciseAuditDuties_every_paragraph (.ca32458x2 (exampleAudit scope32458))
  | .ca8258x2 => interpretationOf library exciseAuditDutiesCode exciseAuditDutiesPlan
      .exciseAuditDuties .exciseAuditDuties exciseAuditDuties_every_paragraph (.ca8258x2 (exampleAudit scope8258))
  | .ca41133x2 => interpretationOf library exciseAuditDutiesCode exciseAuditDutiesPlan
      .exciseAuditDuties .exciseAuditDuties exciseAuditDuties_every_paragraph (.ca41133x2 (exampleAudit scope41133))
  | .ca43507x2 => interpretationOf library exciseAuditDutiesCode exciseAuditDutiesPlan
      .exciseAuditDuties .exciseAuditDuties exciseAuditDuties_every_paragraph (.ca43507x2 (exampleAudit scope43507))
  | .ca45855x6x2 => interpretationOf library exciseAuditDutiesCode exciseAuditDutiesPlan
      .exciseAuditDuties .exciseAuditDuties exciseAuditDuties_every_paragraph (.ca45855x6x2 (exampleAudit scope45855x6))
  | .ca46607x2 => interpretationOf library exciseAuditDutiesCode exciseAuditDutiesPlan
      .exciseAuditDuties .exciseAuditDuties exciseAuditDuties_every_paragraph (.ca46607x2 (exampleAudit scope46607))
  | .ca50155x6x2 => interpretationOf library exciseAuditDutiesCode exciseAuditDutiesPlan
      .exciseAuditDuties .exciseAuditDuties exciseAuditDuties_every_paragraph (.ca50155x6x2 (exampleAudit scope50155x6))
  | .ca55306x2 => interpretationOf library exciseAuditDutiesCode exciseAuditDutiesPlan
      .exciseAuditDuties .exciseAuditDuties exciseAuditDuties_every_paragraph (.ca55306x2 (exampleAudit scope55306))
  | .ca60611x2 => interpretationOf library exciseAuditDutiesCode exciseAuditDutiesPlan
      .exciseAuditDuties .exciseAuditDuties exciseAuditDuties_every_paragraph (.ca60611x2 (exampleAudit scope60611))
  | .ca30457x3 => interpretationOf library exciseInspectionCode exciseInspectionPlan
      .exciseInspection .exciseInspection exciseInspection_every_paragraph (.ca30457x3 "30454")
  | .ca9259x3 => interpretationOf library exciseInspectionCode exciseInspectionPlan
      .exciseInspection .exciseInspection exciseInspection_every_paragraph (.ca9259x3 "9254")
  | .ca32458x3 => interpretationOf library exciseInspectionCode exciseInspectionPlan
      .exciseInspection .exciseInspection exciseInspection_every_paragraph (.ca32458x3 "32453")
  | .ca43507x3 => interpretationOf library exciseInspectionCode exciseInspectionPlan
      .exciseInspection .exciseInspection exciseInspection_every_paragraph (.ca43507x3 "43502")
  | .ca45855x6x3 => interpretationOf library exciseInspectionCode exciseInspectionPlan
      .exciseInspection .exciseInspection exciseInspection_every_paragraph (.ca45855x6x3 "45852")
  | .ca46607x3 => interpretationOf library exciseInspectionCode exciseInspectionPlan
      .exciseInspection .exciseInspection exciseInspection_every_paragraph (.ca46607x3 "46603")
  | .ca50155x6x3 => interpretationOf library exciseInspectionCode exciseInspectionPlan
      .exciseInspection .exciseInspection exciseInspection_every_paragraph (.ca50155x6x3 "50153")
  | .ca55306x3 => interpretationOf library exciseInspectionCode exciseInspectionPlan
      .exciseInspection .exciseInspection exciseInspection_every_paragraph (.ca55306x3 "55302")
  | .ca41133x3 => interpretationOf library exciseInspectionCode exciseInspectionPlan
      .exciseInspection .exciseInspection exciseInspection_every_paragraph (.ca41133x3 "41130")
  | .ca60611x3 => interpretationOf library exciseInspectionCode exciseInspectionPlan
      .exciseInspection .exciseInspection exciseInspection_every_paragraph (.ca60611x3 "60606")
  | .ca8258x3 => interpretationOf library exciseInspectionCode exciseInspectionPlan
      .exciseInspection .exciseInspection exciseInspection_every_paragraph (.ca8258x3 "8253")
  | .ca30457x4 => interpretationOf library exciseAuditBillCode exciseAuditBillPlan
      .exciseAuditBill .exciseAuditBill exciseAuditBill_every_paragraph (.ca30457x4 (exampleAudit scope30457))
  | .ca32458x4 => interpretationOf library exciseAuditBillCode exciseAuditBillPlan
      .exciseAuditBill .exciseAuditBill exciseAuditBill_every_paragraph (.ca32458x4 (exampleAudit scope32458))
  | .ca43507x4 => interpretationOf library exciseAuditBillCode exciseAuditBillPlan
      .exciseAuditBill .exciseAuditBill exciseAuditBill_every_paragraph (.ca43507x4 (exampleAudit scope43507))
  | .ca45855x6x4 => interpretationOf library exciseAuditBillCode exciseAuditBillPlan
      .exciseAuditBill .exciseAuditBill exciseAuditBill_every_paragraph (.ca45855x6x4 (exampleAudit scope45855x6))
  | .ca46607x4 => interpretationOf library exciseAuditBillCode exciseAuditBillPlan
      .exciseAuditBill .exciseAuditBill exciseAuditBill_every_paragraph (.ca46607x4 (exampleAudit scope46607))
  | .ca50155x6x4 => interpretationOf library exciseAuditBillCode exciseAuditBillPlan
      .exciseAuditBill .exciseAuditBill exciseAuditBill_every_paragraph (.ca50155x6x4 (exampleAudit scope50155x6))
  | .ca55306x4 => interpretationOf library exciseAuditBillCode exciseAuditBillPlan
      .exciseAuditBill .exciseAuditBill exciseAuditBill_every_paragraph (.ca55306x4 (exampleAudit scope55306))
  | .ca60611x4 => interpretationOf library exciseAuditBillCode exciseAuditBillPlan
      .exciseAuditBill .exciseAuditBill exciseAuditBill_every_paragraph (.ca60611x4 (exampleAudit scope60611))
  | .ca8258x4 => interpretationOf library exciseAuditBillCode exciseAuditBillPlan
      .exciseAuditBill .exciseAuditBill exciseAuditBill_every_paragraph (.ca8258x4 (exampleAudit scope8258))
  | .ca9259x4 => interpretationOf library exciseAuditBillCode exciseAuditBillPlan
      .exciseAuditBill .exciseAuditBill exciseAuditBill_every_paragraph (.ca9259x4 (exampleAudit scope9259))
  | .ca41133x4 => interpretationOf library exciseAuditBillCode exciseAuditBillPlan
      .exciseAuditBill .exciseAuditBill exciseAuditBill_every_paragraph (.ca41133x4 (exampleAudit scope41133))
  | .ca30458 => interpretationOf library safeguardScopeCode safeguardScopePlan
      .safeguardScope .safeguardScope safeguardScope_every_paragraph (.ca30458 ⟨true,0,false⟩)
  | .ca32460 => interpretationOf library safeguardScopeCode safeguardScopePlan
      .safeguardScope .safeguardScope safeguardScope_every_paragraph (.ca32460 ⟨true,0,false⟩)
  | .ca40200 => interpretationOf library safeguardScopeCode safeguardScopePlan
      .safeguardScope .safeguardScope safeguardScope_every_paragraph (.ca40200 ⟨true,0,false⟩)
  | .ca41160 => interpretationOf library safeguardScopeCode safeguardScopePlan
      .safeguardScope .safeguardScope safeguardScope_every_paragraph (.ca41160 ⟨true,0,false⟩)
  | .ca43511 => interpretationOf library safeguardScopeCode safeguardScopePlan
      .safeguardScope .safeguardScope safeguardScope_every_paragraph (.ca43511 ⟨true,0,false⟩)
  | .ca45856 => interpretationOf library safeguardScopeCode safeguardScopePlan
      .safeguardScope .safeguardScope safeguardScope_every_paragraph (.ca45856 ⟨true,0,false⟩)
  | .ca46611 => interpretationOf library safeguardScopeCode safeguardScopePlan
      .safeguardScope .safeguardScope safeguardScope_every_paragraph (.ca46611 ⟨true,0,false⟩)
  | .ca50156 => interpretationOf library safeguardScopeCode safeguardScopePlan
      .safeguardScope .safeguardScope safeguardScope_every_paragraph (.ca50156 ⟨true,0,false⟩)
  | .ca55321 => interpretationOf library safeguardScopeCode safeguardScopePlan
      .safeguardScope .safeguardScope safeguardScope_every_paragraph (.ca55321 ⟨true,0,false⟩)
  | .ca60621 => interpretationOf library safeguardScopeCode safeguardScopePlan
      .safeguardScope .safeguardScope safeguardScope_every_paragraph (.ca60621 ⟨true,0,false⟩)
  | .ca8260 => interpretationOf library safeguardScopeCode safeguardScopePlan
      .safeguardScope .safeguardScope safeguardScope_every_paragraph (.ca8260 ⟨true,0,false⟩)
  | .ca9260 => interpretationOf library safeguardScopeCode safeguardScopePlan
      .safeguardScope .safeguardScope safeguardScope_every_paragraph (.ca9260 ⟨true,0,false⟩)
  | .ca21003 => interpretationOf library safeguardScopeCode safeguardScopePlan
      .safeguardScope .safeguardScope safeguardScope_every_paragraph (.ca21003 ⟨true,10,false⟩)
  | .ca30458x1 => interpretationOf library safeguardStayCode safeguardStayPlan
      .safeguardStay .safeguardStay safeguardStay_every_paragraph (.ca30458x1 overlappingStay)
  | .ca32461 => interpretationOf library safeguardStayCode safeguardStayPlan
      .safeguardStay .safeguardStay safeguardStay_every_paragraph (.ca32461 overlappingStay)
  | .ca40201 => interpretationOf library safeguardStayCode safeguardStayPlan
      .safeguardStay .safeguardStay safeguardStay_every_paragraph (.ca40201 overlappingStay)
  | .ca43512 => interpretationOf library safeguardStayCode safeguardStayPlan
      .safeguardStay .safeguardStay safeguardStay_every_paragraph (.ca43512 overlappingStay)
  | .ca45857 => interpretationOf library safeguardStayCode safeguardStayPlan
      .safeguardStay .safeguardStay safeguardStay_every_paragraph (.ca45857 overlappingStay)
  | .ca46612 => interpretationOf library safeguardStayCode safeguardStayPlan
      .safeguardStay .safeguardStay safeguardStay_every_paragraph (.ca46612 overlappingStay)
  | .ca50156x1 => interpretationOf library safeguardStayCode safeguardStayPlan
      .safeguardStay .safeguardStay safeguardStay_every_paragraph (.ca50156x1 overlappingStay)
  | .ca55322 => interpretationOf library safeguardStayCode safeguardStayPlan
      .safeguardStay .safeguardStay safeguardStay_every_paragraph (.ca55322 overlappingStay)
  | .ca60622 => interpretationOf library safeguardStayCode safeguardStayPlan
      .safeguardStay .safeguardStay safeguardStay_every_paragraph (.ca60622 overlappingStay)
  | .ca8261 => interpretationOf library safeguardStayCode safeguardStayPlan
      .safeguardStay .safeguardStay safeguardStay_every_paragraph (.ca8261 overlappingStay)
  | .ca9261 => interpretationOf library safeguardStayCode safeguardStayPlan
      .safeguardStay .safeguardStay safeguardStay_every_paragraph (.ca9261 overlappingStay)
  | .ca41161 => interpretationOf library safeguardStayCode safeguardStayPlan
      .safeguardStay .safeguardStay safeguardStay_every_paragraph (.ca41161 overlappingStay)
  | .ca30458x3 => interpretationOf library payerHearingCode payerHearingPlan
      .payerHearing .payerHearing payerHearing_every_paragraph (.ca30458x3 [⟨true,true,true,true⟩])
  | .ca32463 => interpretationOf library payerHearingCode payerHearingPlan
      .payerHearing .payerHearing payerHearing_every_paragraph (.ca32463 [⟨true,true,true,true⟩])
  | .ca40203 => interpretationOf library payerHearingCode payerHearingPlan
      .payerHearing .payerHearing payerHearing_every_paragraph (.ca40203 [⟨true,true,true,true⟩])
  | .ca41163 => interpretationOf library payerHearingCode payerHearingPlan
      .payerHearing .payerHearing payerHearing_every_paragraph (.ca41163 [⟨true,true,true,true⟩])
  | .ca43514 => interpretationOf library payerHearingCode payerHearingPlan
      .payerHearing .payerHearing payerHearing_every_paragraph (.ca43514 [⟨true,true,true,true⟩])
  | .ca45859 => interpretationOf library payerHearingCode payerHearingPlan
      .payerHearing .payerHearing payerHearing_every_paragraph (.ca45859 [⟨true,true,true,true⟩])
  | .ca46614 => interpretationOf library payerHearingCode payerHearingPlan
      .payerHearing .payerHearing payerHearing_every_paragraph (.ca46614 [⟨true,true,true,true⟩])
  | .ca50156x3 => interpretationOf library payerHearingCode payerHearingPlan
      .payerHearing .payerHearing payerHearing_every_paragraph (.ca50156x3 [⟨true,true,true,true⟩])
  | .ca55324 => interpretationOf library payerHearingCode payerHearingPlan
      .payerHearing .payerHearing payerHearing_every_paragraph (.ca55324 [⟨true,true,true,true⟩])
  | .ca60624 => interpretationOf library payerHearingCode payerHearingPlan
      .payerHearing .payerHearing payerHearing_every_paragraph (.ca60624 [⟨true,true,true,true⟩])
  | .ca8263 => interpretationOf library payerHearingCode payerHearingPlan
      .payerHearing .payerHearing payerHearing_every_paragraph (.ca8263 [⟨true,true,true,true⟩])
  | .ca9263 => interpretationOf library payerHearingCode payerHearingPlan
      .payerHearing .payerHearing payerHearing_every_paragraph (.ca9263 [⟨true,true,true,true⟩])
  | .ca30458x5 => interpretationOf library staffRevenueGoalsCode staffRevenueGoalsPlan
      .staffRevenueGoals .staffRevenueGoals staffRevenueGoals_every_paragraph (.ca30458x5 receivablesOnly)
  | .ca32465 => interpretationOf library staffRevenueGoalsCode staffRevenueGoalsPlan
      .staffRevenueGoals .staffRevenueGoals staffRevenueGoals_every_paragraph (.ca32465 receivablesOnly)
  | .ca40205 => interpretationOf library staffRevenueGoalsCode staffRevenueGoalsPlan
      .staffRevenueGoals .staffRevenueGoals staffRevenueGoals_every_paragraph (.ca40205 receivablesOnly)
  | .ca43516 => interpretationOf library staffRevenueGoalsCode staffRevenueGoalsPlan
      .staffRevenueGoals .staffRevenueGoals staffRevenueGoals_every_paragraph (.ca43516 receivablesOnly)
  | .ca45861 => interpretationOf library staffRevenueGoalsCode staffRevenueGoalsPlan
      .staffRevenueGoals .staffRevenueGoals staffRevenueGoals_every_paragraph (.ca45861 receivablesOnly)
  | .ca50156x5 => interpretationOf library staffRevenueGoalsCode staffRevenueGoalsPlan
      .staffRevenueGoals .staffRevenueGoals staffRevenueGoals_every_paragraph (.ca50156x5 receivablesOnly)
  | .ca60626 => interpretationOf library staffRevenueGoalsCode staffRevenueGoalsPlan
      .staffRevenueGoals .staffRevenueGoals staffRevenueGoals_every_paragraph (.ca60626 receivablesOnly)
  | .ca8265 => interpretationOf library staffRevenueGoalsCode staffRevenueGoalsPlan
      .staffRevenueGoals .staffRevenueGoals staffRevenueGoals_every_paragraph (.ca8265 receivablesOnly)
  | .ca9265 => interpretationOf library staffRevenueGoalsCode staffRevenueGoalsPlan
      .staffRevenueGoals .staffRevenueGoals staffRevenueGoals_every_paragraph (.ca9265 receivablesOnly)
  | .ca41165 => interpretationOf library staffRevenueGoalsCode staffRevenueGoalsPlan
      .staffRevenueGoals .staffRevenueGoals staffRevenueGoals_every_paragraph (.ca41165 receivablesOnly)
  | .ca46616 => interpretationOf library staffRevenueGoalsCode staffRevenueGoalsPlan
      .staffRevenueGoals .staffRevenueGoals staffRevenueGoals_every_paragraph (.ca46616 receivablesOnly)
  | .ca55326 => interpretationOf library staffRevenueGoalsCode staffRevenueGoalsPlan
      .staffRevenueGoals .staffRevenueGoals staffRevenueGoals_every_paragraph (.ca55326 receivablesOnly)
  | .ca21008 => interpretationOf library staffRevenueGoalsCode staffRevenueGoalsPlan
      .staffRevenueGoals .staffRevenueGoals staffRevenueGoals_every_paragraph (.ca21008 receivablesOnly)
  | .ca30458x6 => interpretationOf library staffContactCode staffContactPlan
      .staffContact .staffContact staffContact_every_paragraph (.ca30458x6 ⟨true,true,false,false⟩)
  | .ca32466 => interpretationOf library staffContactCode staffContactPlan
      .staffContact .staffContact staffContact_every_paragraph (.ca32466 ⟨true,true,false,false⟩)
  | .ca40206 => interpretationOf library staffContactCode staffContactPlan
      .staffContact .staffContact staffContact_every_paragraph (.ca40206 ⟨true,true,false,false⟩)
  | .ca43517 => interpretationOf library staffContactCode staffContactPlan
      .staffContact .staffContact staffContact_every_paragraph (.ca43517 ⟨true,true,false,false⟩)
  | .ca45862 => interpretationOf library staffContactCode staffContactPlan
      .staffContact .staffContact staffContact_every_paragraph (.ca45862 ⟨true,true,false,false⟩)
  | .ca46617 => interpretationOf library staffContactCode staffContactPlan
      .staffContact .staffContact staffContact_every_paragraph (.ca46617 ⟨true,true,false,false⟩)
  | .ca50156x6 => interpretationOf library staffContactCode staffContactPlan
      .staffContact .staffContact staffContact_every_paragraph (.ca50156x6 ⟨true,true,false,false⟩)
  | .ca55327 => interpretationOf library staffContactCode staffContactPlan
      .staffContact .staffContact staffContact_every_paragraph (.ca55327 ⟨true,true,false,false⟩)
  | .ca60627 => interpretationOf library staffContactCode staffContactPlan
      .staffContact .staffContact staffContact_every_paragraph (.ca60627 ⟨true,true,false,false⟩)
  | .ca8266 => interpretationOf library staffContactCode staffContactPlan
      .staffContact .staffContact staffContact_every_paragraph (.ca8266 ⟨true,true,false,false⟩)
  | .ca9266 => interpretationOf library staffContactCode staffContactPlan
      .staffContact .staffContact staffContact_every_paragraph (.ca9266 ⟨true,true,false,false⟩)
  | .ca41166 => interpretationOf library staffContactCode staffContactPlan
      .staffContact .staffContact staffContact_every_paragraph (.ca41166 ⟨true,true,false,false⟩)
  | .ca21009 => interpretationOf library staffContactCode staffContactPlan
      .staffContact .staffContact staffContact_every_paragraph (.ca21009 ⟨true,true,false,false⟩)
  | .ca30458x7 => interpretationOf library overdueReviewsCode overdueReviewsPlan
      .overdueReviews .overdueReviews overdueReviews_every_paragraph (.ca30458x7 ⟨.amendedReturnRefund,91,some 90⟩)
  | .ca32467 => interpretationOf library overdueReviewsCode overdueReviewsPlan
      .overdueReviews .overdueReviews overdueReviews_every_paragraph (.ca32467 ⟨.amendedReturnRefund,91,some 90⟩)
  | .ca60628 => interpretationOf library overdueReviewsCode overdueReviewsPlan
      .overdueReviews .overdueReviews overdueReviews_every_paragraph (.ca60628 ⟨.amendedReturnRefund,91,some 90⟩)
  | .ca8267 => interpretationOf library overdueReviewsCode overdueReviewsPlan
      .overdueReviews .overdueReviews overdueReviews_every_paragraph (.ca8267 ⟨.amendedReturnRefund,91,some 90⟩)
  | .ca40207 => interpretationOf library overdueReviewsCode overdueReviewsPlan
      .overdueReviews .overdueReviews overdueReviews_every_paragraph (.ca40207 ⟨.amendedReturnRefund,91,some 90⟩)
  | .ca41167 => interpretationOf library overdueReviewsCode overdueReviewsPlan
      .overdueReviews .overdueReviews overdueReviews_every_paragraph (.ca41167 ⟨.amendedReturnRefund,91,some 90⟩)
  | .ca55328 => interpretationOf library overdueReviewsCode overdueReviewsPlan
      .overdueReviews .overdueReviews overdueReviews_every_paragraph (.ca55328 ⟨.amendedReturnRefund,91,some 90⟩)
  | .ca9267 => interpretationOf library overdueReviewsCode overdueReviewsPlan
      .overdueReviews .overdueReviews overdueReviews_every_paragraph (.ca9267 ⟨.amendedReturnRefund,91,some 90⟩)
  | .ca43518 => interpretationOf library overdueReviewsCode overdueReviewsPlan
      .overdueReviews .overdueReviews overdueReviews_every_paragraph (.ca43518 ⟨.amendedReturnRefund,91,some 90⟩)
  | .ca45863 => interpretationOf library overdueReviewsCode overdueReviewsPlan
      .overdueReviews .overdueReviews overdueReviews_every_paragraph (.ca45863 ⟨.amendedReturnRefund,91,some 90⟩)
  | .ca46618 => interpretationOf library overdueReviewsCode overdueReviewsPlan
      .overdueReviews .overdueReviews overdueReviews_every_paragraph (.ca46618 ⟨.amendedReturnRefund,91,some 90⟩)
  | .ca50156x7 => interpretationOf library overdueReviewsCode overdueReviewsPlan
      .overdueReviews .overdueReviews overdueReviews_every_paragraph (.ca50156x7 ⟨.amendedReturnRefund,91,some 90⟩)
  | .ca21010 => interpretationOf library overdueReviewsCode overdueReviewsPlan
      .overdueReviews .overdueReviews overdueReviews_every_paragraph (.ca21010 ⟨.amendedReturnRefund,91,some 90⟩)

def catalog : List Code := [
  .ca30457x2, .ca9259x2, .ca32458x2, .ca8258x2, .ca41133x2,
  .ca43507x2, .ca45855x6x2, .ca46607x2, .ca50155x6x2, .ca55306x2,
  .ca60611x2, .ca30457x3, .ca9259x3, .ca32458x3, .ca43507x3,
  .ca45855x6x3, .ca46607x3, .ca50155x6x3, .ca55306x3, .ca41133x3,
  .ca60611x3, .ca8258x3, .ca30457x4, .ca32458x4, .ca43507x4,
  .ca45855x6x4, .ca46607x4, .ca50155x6x4, .ca55306x4, .ca60611x4,
  .ca8258x4, .ca9259x4, .ca41133x4, .ca30458, .ca32460,
  .ca40200, .ca41160, .ca43511, .ca45856, .ca46611,
  .ca50156, .ca55321, .ca60621, .ca8260, .ca9260,
  .ca21003, .ca30458x1, .ca32461, .ca40201, .ca43512,
  .ca45857, .ca46612, .ca50156x1, .ca55322, .ca60622,
  .ca8261, .ca9261, .ca41161, .ca30458x3, .ca32463,
  .ca40203, .ca41163, .ca43514, .ca45859, .ca46614,
  .ca50156x3, .ca55324, .ca60624, .ca8263, .ca9263,
  .ca30458x5, .ca32465, .ca40205, .ca43516, .ca45861,
  .ca50156x5, .ca60626, .ca8265, .ca9265, .ca41165,
  .ca46616, .ca55326, .ca21008, .ca30458x6, .ca32466,
  .ca40206, .ca43517, .ca45862, .ca46617, .ca50156x6,
  .ca55327, .ca60627, .ca8266, .ca9266, .ca41166,
  .ca21009, .ca30458x7, .ca32467, .ca60628, .ca8267,
  .ca40207, .ca41167, .ca55328, .ca9267, .ca43518,
  .ca45863, .ca46618, .ca50156x7, .ca21010]
end TaxLaw.StateProcedureExciseAuditDutiesLaw
