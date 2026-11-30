import TaxLaw.StateProcedureConferenceRightsRules
namespace TaxLaw.StateProcedureConferenceRightsLaw
open Lean
open TaxLaw.StateProcedureLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def conferenceRightsCode : ConferenceRightsQuestion → Code
  | .ca30458x8 .. => .ca30458x8
  | .ca32468 .. => .ca32468
  | .ca43519 .. => .ca43519
  | .ca45864 .. => .ca45864
  | .ca46619 .. => .ca46619
  | .ca50156x8 .. => .ca50156x8
  | .ca55329 .. => .ca55329
  | .ca60629 .. => .ca60629
  | .ca8268 .. => .ca8268
  | .ca9268 .. => .ca9268
  | .ca41168 .. => .ca41168
  | .ca21011 .. => .ca21011

theorem conferenceRights_every_paragraph (x : ConferenceRightsQuestion) :
    coveredRows (conferenceRightsPlan x) (conferenceRightsCode x).words ∧
    consequence ⟨conferenceRightsCode x,some true,.conferenceRights x⟩ = .effect (.conferenceRights (decidePlan (conferenceRightsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def payerCommunicationsCode : PayerCommunicationsQuestion → Code
  | .ca30458x4 .. => .ca30458x4
  | .ca32464 .. => .ca32464
  | .ca40204 .. => .ca40204
  | .ca60625 .. => .ca60625
  | .ca8264 .. => .ca8264
  | .ca9264 .. => .ca9264
  | .ca43515 .. => .ca43515
  | .ca55325 .. => .ca55325
  | .ca45860 .. => .ca45860
  | .ca50156x4 .. => .ca50156x4
  | .ca41164 .. => .ca41164
  | .ca46615 .. => .ca46615
  | .ca21007 .. => .ca21007

theorem payerCommunications_every_paragraph (x : PayerCommunicationsQuestion) :
    coveredRows (payerCommunicationsPlan x) (payerCommunicationsCode x).words ∧
    consequence ⟨payerCommunicationsCode x,some true,.payerCommunications x⟩ = .effect (.payerCommunications (decidePlan (payerCommunicationsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def taxEducationCode : TaxEducationQuestion → Code
  | .ca30458x2 .. => .ca30458x2
  | .ca32462 .. => .ca32462
  | .ca60623 .. => .ca60623
  | .ca8262 .. => .ca8262
  | .ca9262 .. => .ca9262
  | .ca43513 .. => .ca43513
  | .ca55323 .. => .ca55323
  | .ca45858 .. => .ca45858
  | .ca46613 .. => .ca46613
  | .ca40202 .. => .ca40202
  | .ca41162 .. => .ca41162
  | .ca50156x2 .. => .ca50156x2
  | .ca21005 .. => .ca21005

theorem taxEducation_every_paragraph (x : TaxEducationQuestion) :
    coveredRows (taxEducationPlan x) (taxEducationCode x).words ∧
    consequence ⟨taxEducationCode x,some true,.taxEducation x⟩ = .effect (.taxEducation (decidePlan (taxEducationPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def franchiseRightsActCode : FranchiseRightsActQuestion → Code
  | .ca21001 .. => .ca21001
  | .ca21002 .. => .ca21002
  | .ca21003x1 .. => .ca21003x1
  | .ca21003x5 .. => .ca21003x5
  | .ca21006 .. => .ca21006

theorem franchiseRightsAct_every_paragraph (x : FranchiseRightsActQuestion) :
    coveredRows (franchiseRightsActPlan x) (franchiseRightsActCode x).words ∧
    consequence ⟨franchiseRightsActCode x,some true,.franchiseRightsAct x⟩ = .effect (.franchiseRightsAct (decidePlan (franchiseRightsActPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def franchiseAdvocateCode : FranchiseAdvocateQuestion → Code
  | .ca21004 .. => .ca21004

theorem franchiseAdvocate_every_paragraph (x : FranchiseAdvocateQuestion) :
    coveredRows (franchiseAdvocatePlan x) (franchiseAdvocateCode x).words ∧
    consequence ⟨franchiseAdvocateCode x,some true,.franchiseAdvocate x⟩ = .effect (.franchiseAdvocate (decidePlan (franchiseAdvocatePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def franchiseCollectionRightsCode : FranchiseCollectionRightsQuestion → Code
  | .ca21015 .. => .ca21015
  | .ca21023 .. => .ca21023
  | .ca21024 .. => .ca21024
  | .ca21025 .. => .ca21025
  | .ca21026 .. => .ca21026
  | .ca21027 .. => .ca21027

theorem franchiseCollectionRights_every_paragraph (x : FranchiseCollectionRightsQuestion) :
    coveredRows (franchiseCollectionRightsPlan x) (franchiseCollectionRightsCode x).words ∧
    consequence ⟨franchiseCollectionRightsCode x,some true,.franchiseCollectionRights x⟩ = .effect (.franchiseCollectionRights (decidePlan (franchiseCollectionRightsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def agencyDisciplineCode : AgencyDisciplineQuestion → Code
  | .ca30459 .. => .ca30459
  | .ca32470 .. => .ca32470
  | .ca40210 .. => .ca40210
  | .ca41170 .. => .ca41170
  | .ca43521 .. => .ca43521
  | .ca45866 .. => .ca45866
  | .ca50156x10 .. => .ca50156x10
  | .ca55331 .. => .ca55331
  | .ca8270 .. => .ca8270
  | .ca60631 .. => .ca60631
  | .ca46621 .. => .ca46621
  | .ca9270 .. => .ca9270
  | .ca21014 .. => .ca21014

theorem agencyDiscipline_every_paragraph (x : AgencyDisciplineQuestion) :
    coveredRows (agencyDisciplinePlan x) (agencyDisciplineCode x).words ∧
    consequence ⟨agencyDisciplineCode x,some true,.agencyDiscipline x⟩ = .effect (.agencyDiscipline (decidePlan (agencyDisciplinePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def excisePartnershipCode : ExcisePartnershipQuestion → Code
  | .ca30353 .. => .ca30353
  | .ca32388 .. => .ca32388
  | .ca40166 .. => .ca40166
  | .ca41127x5 .. => .ca41127x5
  | .ca43447 .. => .ca43447
  | .ca45608 .. => .ca45608
  | .ca46463 .. => .ca46463
  | .ca50138x5 .. => .ca50138x5
  | .ca55208 .. => .ca55208
  | .ca60492 .. => .ca60492
  | .ca7983 .. => .ca7983
  | .ca9032 .. => .ca9032
  | .ca38576 .. => .ca38576

theorem excisePartnership_every_paragraph (x : ExcisePartnershipQuestion) :
    coveredRows (excisePartnershipPlan x) (excisePartnershipCode x).words ∧
    consequence ⟨excisePartnershipCode x,some true,.excisePartnership x⟩ = .effect (.excisePartnership (decidePlan (excisePartnershipPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def exciseLevyAdjustmentCode : ExciseLevyAdjustmentQuestion → Code
  | .ca30459x3 .. => .ca30459x3
  | .ca32473 .. => .ca32473
  | .ca40213 .. => .ca40213
  | .ca41173 .. => .ca41173
  | .ca43524 .. => .ca43524
  | .ca45869 .. => .ca45869
  | .ca46624 .. => .ca46624
  | .ca50156x13 .. => .ca50156x13
  | .ca8273 .. => .ca8273
  | .ca9273 .. => .ca9273
  | .ca55334 .. => .ca55334
  | .ca60633 .. => .ca60633

theorem exciseLevyAdjustment_every_paragraph (x : ExciseLevyAdjustmentQuestion) :
    coveredRows (exciseLevyAdjustmentPlan x) (exciseLevyAdjustmentCode x).words ∧
    consequence ⟨exciseLevyAdjustmentCode x,some true,.exciseLevyAdjustment x⟩ = .effect (.exciseLevyAdjustment (decidePlan (exciseLevyAdjustmentPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def installmentStatementCode : InstallmentStatementQuestion → Code
  | .ca11253x5 .. => .ca11253x5
  | .ca38504x5 .. => .ca38504x5
  | .ca41127x7 .. => .ca41127x7
  | .ca43448x5 .. => .ca43448x5
  | .ca45609x5 .. => .ca45609x5
  | .ca46464x5 .. => .ca46464x5
  | .ca50138x7 .. => .ca50138x7
  | .ca55209x5 .. => .ca55209x5
  | .ca60493x5 .. => .ca60493x5
  | .ca9033x5 .. => .ca9033x5
  | .ca30354x5 .. => .ca30354x5
  | .ca32389x5 .. => .ca32389x5
  | .ca40167x5 .. => .ca40167x5

theorem installmentStatement_every_paragraph (x : InstallmentStatementQuestion) :
    coveredRows (installmentStatementPlan x) (installmentStatementCode x).words ∧
    consequence ⟨installmentStatementCode x,some true,.installmentStatement x⟩ = .effect (.installmentStatement (decidePlan (installmentStatementPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def costOfCollectionCode : CostOfCollectionQuestion → Code
  | .ca30354x7 .. => .ca30354x7
  | .ca32390 .. => .ca32390
  | .ca38577 .. => .ca38577
  | .ca43449 .. => .ca43449
  | .ca60495 .. => .ca60495
  | .ca9035 .. => .ca9035
  | .ca45610 .. => .ca45610
  | .ca46466 .. => .ca46466
  | .ca50138x8 .. => .ca50138x8
  | .ca55211 .. => .ca55211
  | .ca40168 .. => .ca40168
  | .ca41127x8 .. => .ca41127x8
  | .ca11534 .. => .ca11534

theorem costOfCollection_every_paragraph (x : CostOfCollectionQuestion) :
    coveredRows (costOfCollectionPlan x) (costOfCollectionCode x).words ∧
    consequence ⟨costOfCollectionCode x,some true,.costOfCollection x⟩ = .effect (.costOfCollection (decidePlan (costOfCollectionPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .ca30458x8 => interpretationOf library conferenceRightsCode conferenceRightsPlan
      .conferenceRights .conferenceRights conferenceRights_every_paragraph (.ca30458x8 (lateRecordingNotice false))
  | .ca32468 => interpretationOf library conferenceRightsCode conferenceRightsPlan
      .conferenceRights .conferenceRights conferenceRights_every_paragraph (.ca32468 (lateRecordingNotice false))
  | .ca43519 => interpretationOf library conferenceRightsCode conferenceRightsPlan
      .conferenceRights .conferenceRights conferenceRights_every_paragraph (.ca43519 (lateRecordingNotice false))
  | .ca45864 => interpretationOf library conferenceRightsCode conferenceRightsPlan
      .conferenceRights .conferenceRights conferenceRights_every_paragraph (.ca45864 (lateRecordingNotice false))
  | .ca46619 => interpretationOf library conferenceRightsCode conferenceRightsPlan
      .conferenceRights .conferenceRights conferenceRights_every_paragraph (.ca46619 (lateRecordingNotice false))
  | .ca50156x8 => interpretationOf library conferenceRightsCode conferenceRightsPlan
      .conferenceRights .conferenceRights conferenceRights_every_paragraph (.ca50156x8 (lateRecordingNotice false))
  | .ca55329 => interpretationOf library conferenceRightsCode conferenceRightsPlan
      .conferenceRights .conferenceRights conferenceRights_every_paragraph (.ca55329 (lateRecordingNotice false))
  | .ca60629 => interpretationOf library conferenceRightsCode conferenceRightsPlan
      .conferenceRights .conferenceRights conferenceRights_every_paragraph (.ca60629 (lateRecordingNotice false))
  | .ca8268 => interpretationOf library conferenceRightsCode conferenceRightsPlan
      .conferenceRights .conferenceRights conferenceRights_every_paragraph (.ca8268 (lateRecordingNotice false))
  | .ca9268 => interpretationOf library conferenceRightsCode conferenceRightsPlan
      .conferenceRights .conferenceRights conferenceRights_every_paragraph (.ca9268 (lateRecordingNotice false))
  | .ca41168 => interpretationOf library conferenceRightsCode conferenceRightsPlan
      .conferenceRights .conferenceRights conferenceRights_every_paragraph (.ca41168 (lateRecordingNotice false))
  | .ca21011 => interpretationOf library conferenceRightsCode conferenceRightsPlan
      .conferenceRights .conferenceRights conferenceRights_every_paragraph (.ca21011 (lateRecordingNotice true))
  | .ca30458x4 => interpretationOf library payerCommunicationsCode payerCommunicationsPlan
      .payerCommunications .payerCommunications payerCommunications_every_paragraph (.ca30458x4 ⟨.annualMailedIssue,false,false,false⟩)
  | .ca32464 => interpretationOf library payerCommunicationsCode payerCommunicationsPlan
      .payerCommunications .payerCommunications payerCommunications_every_paragraph (.ca32464 ⟨.annualMailedIssue,false,false,false⟩)
  | .ca40204 => interpretationOf library payerCommunicationsCode payerCommunicationsPlan
      .payerCommunications .payerCommunications payerCommunications_every_paragraph (.ca40204 ⟨.annualMailedIssue,false,false,false⟩)
  | .ca60625 => interpretationOf library payerCommunicationsCode payerCommunicationsPlan
      .payerCommunications .payerCommunications payerCommunications_every_paragraph (.ca60625 ⟨.annualMailedIssue,false,false,false⟩)
  | .ca8264 => interpretationOf library payerCommunicationsCode payerCommunicationsPlan
      .payerCommunications .payerCommunications payerCommunications_every_paragraph (.ca8264 ⟨.annualMailedIssue,false,false,false⟩)
  | .ca9264 => interpretationOf library payerCommunicationsCode payerCommunicationsPlan
      .payerCommunications .payerCommunications payerCommunications_every_paragraph (.ca9264 ⟨.annualMailedIssue,false,false,false⟩)
  | .ca43515 => interpretationOf library payerCommunicationsCode payerCommunicationsPlan
      .payerCommunications .payerCommunications payerCommunications_every_paragraph (.ca43515 ⟨.annualMailedIssue,false,false,false⟩)
  | .ca55325 => interpretationOf library payerCommunicationsCode payerCommunicationsPlan
      .payerCommunications .payerCommunications payerCommunications_every_paragraph (.ca55325 ⟨.annualMailedIssue,false,false,false⟩)
  | .ca45860 => interpretationOf library payerCommunicationsCode payerCommunicationsPlan
      .payerCommunications .payerCommunications payerCommunications_every_paragraph (.ca45860 ⟨.annualMailedIssue,false,false,false⟩)
  | .ca50156x4 => interpretationOf library payerCommunicationsCode payerCommunicationsPlan
      .payerCommunications .payerCommunications payerCommunications_every_paragraph (.ca50156x4 ⟨.annualMailedIssue,false,false,false⟩)
  | .ca41164 => interpretationOf library payerCommunicationsCode payerCommunicationsPlan
      .payerCommunications .payerCommunications payerCommunications_every_paragraph (.ca41164 ⟨.annualMailedIssue,false,false,false⟩)
  | .ca46615 => interpretationOf library payerCommunicationsCode payerCommunicationsPlan
      .payerCommunications .payerCommunications payerCommunications_every_paragraph (.ca46615 ⟨.annualMailedIssue,false,false,false⟩)
  | .ca21007 => interpretationOf library payerCommunicationsCode payerCommunicationsPlan
      .payerCommunications .payerCommunications payerCommunications_every_paragraph (.ca21007 ⟨.annualMailedIssue,false,false,false⟩)
  | .ca30458x2 => interpretationOf library taxEducationCode taxEducationPlan
      .taxEducation .taxEducation taxEducation_every_paragraph (.ca30458x2 ⟨true,true,false,true,true,true,false,true⟩)
  | .ca32462 => interpretationOf library taxEducationCode taxEducationPlan
      .taxEducation .taxEducation taxEducation_every_paragraph (.ca32462 ⟨true,true,false,true,true,true,false,true⟩)
  | .ca60623 => interpretationOf library taxEducationCode taxEducationPlan
      .taxEducation .taxEducation taxEducation_every_paragraph (.ca60623 ⟨true,true,false,true,true,true,false,true⟩)
  | .ca8262 => interpretationOf library taxEducationCode taxEducationPlan
      .taxEducation .taxEducation taxEducation_every_paragraph (.ca8262 ⟨true,true,false,true,true,true,false,true⟩)
  | .ca9262 => interpretationOf library taxEducationCode taxEducationPlan
      .taxEducation .taxEducation taxEducation_every_paragraph (.ca9262 ⟨true,true,false,true,true,true,false,true⟩)
  | .ca43513 => interpretationOf library taxEducationCode taxEducationPlan
      .taxEducation .taxEducation taxEducation_every_paragraph (.ca43513 ⟨true,true,false,true,true,true,false,true⟩)
  | .ca55323 => interpretationOf library taxEducationCode taxEducationPlan
      .taxEducation .taxEducation taxEducation_every_paragraph (.ca55323 ⟨true,true,false,true,true,true,false,true⟩)
  | .ca45858 => interpretationOf library taxEducationCode taxEducationPlan
      .taxEducation .taxEducation taxEducation_every_paragraph (.ca45858 ⟨true,true,false,true,true,true,false,true⟩)
  | .ca46613 => interpretationOf library taxEducationCode taxEducationPlan
      .taxEducation .taxEducation taxEducation_every_paragraph (.ca46613 ⟨true,true,false,true,true,true,false,true⟩)
  | .ca40202 => interpretationOf library taxEducationCode taxEducationPlan
      .taxEducation .taxEducation taxEducation_every_paragraph (.ca40202 ⟨true,true,false,true,true,true,false,true⟩)
  | .ca41162 => interpretationOf library taxEducationCode taxEducationPlan
      .taxEducation .taxEducation taxEducation_every_paragraph (.ca41162 ⟨true,true,false,true,true,true,false,true⟩)
  | .ca50156x2 => interpretationOf library taxEducationCode taxEducationPlan
      .taxEducation .taxEducation taxEducation_every_paragraph (.ca50156x2 ⟨true,true,false,true,true,true,false,true⟩)
  | .ca21005 => interpretationOf library taxEducationCode taxEducationPlan
      .taxEducation .taxEducation taxEducation_every_paragraph (.ca21005 ⟨true,true,false,true,true,true,false,true⟩)
  | .ca21001 => interpretationOf library franchiseRightsActCode franchiseRightsActPlan
      .franchiseRightsAct .franchiseRightsAct franchiseRightsAct_every_paragraph (.ca21001 ())
  | .ca21002 => interpretationOf library franchiseRightsActCode franchiseRightsActPlan
      .franchiseRightsAct .franchiseRightsAct franchiseRightsAct_every_paragraph (.ca21002 ⟨true,false,true,true⟩)
  | .ca21003x1 => interpretationOf library franchiseRightsActCode franchiseRightsActPlan
      .franchiseRightsAct .franchiseRightsAct franchiseRightsAct_every_paragraph (.ca21003x1 (2025,false))
  | .ca21003x5 => interpretationOf library franchiseRightsActCode franchiseRightsActPlan
      .franchiseRightsAct .franchiseRightsAct franchiseRightsAct_every_paragraph (.ca21003x5 (true,false))
  | .ca21006 => interpretationOf library franchiseRightsActCode franchiseRightsActPlan
      .franchiseRightsAct .franchiseRightsAct franchiseRightsAct_every_paragraph (.ca21006 ⟨2025,none,true,[],auditFields⟩)
  | .ca21004 => interpretationOf library franchiseAdvocateCode franchiseAdvocatePlan
      .franchiseAdvocate .franchiseAdvocate franchiseAdvocate_every_paragraph (.ca21004 (advocateExample 50001))
  | .ca21015 => interpretationOf library franchiseCollectionRightsCode franchiseCollectionRightsPlan
      .franchiseCollectionRights .franchiseCollectionRights franchiseCollectionRights_every_paragraph (.ca21015 ⟨⟨2025,1,1⟩,"19011",false,false,false⟩)
  | .ca21023 => interpretationOf library franchiseCollectionRightsCode franchiseCollectionRightsPlan
      .franchiseCollectionRights .franchiseCollectionRights franchiseCollectionRights_every_paragraph (.ca21023 ⟨⟨1998,1,1⟩,true,1,true,false⟩)
  | .ca21024 => interpretationOf library franchiseCollectionRightsCode franchiseCollectionRightsPlan
      .franchiseCollectionRights .franchiseCollectionRights franchiseCollectionRights_every_paragraph (.ca21024 ⟨⟨2025,1,1⟩,19324,true,some 18637,false,false,false,true,true⟩)
  | .ca21025 => interpretationOf library franchiseCollectionRightsCode franchiseCollectionRightsPlan
      .franchiseCollectionRights .franchiseCollectionRights franchiseCollectionRights_every_paragraph (.ca21025 (⟨2025,3,5⟩,false))
  | .ca21026 => interpretationOf library franchiseCollectionRightsCode franchiseCollectionRightsPlan
      .franchiseCollectionRights .franchiseCollectionRights franchiseCollectionRights_every_paragraph (.ca21026 ⟨⟨2025,3,5⟩,true,12340,false,false⟩)
  | .ca21027 => interpretationOf library franchiseCollectionRightsCode franchiseCollectionRightsPlan
      .franchiseCollectionRights .franchiseCollectionRights franchiseCollectionRights_every_paragraph (.ca21027 ⟨"10",false,false,true,true,some ⟨2025,3,5⟩,none,false⟩)
  | .ca30459 => interpretationOf library agencyDisciplineCode agencyDisciplinePlan
      .agencyDiscipline .agencyDiscipline agencyDiscipline_every_paragraph (.ca30459 inquiryExample)
  | .ca32470 => interpretationOf library agencyDisciplineCode agencyDisciplinePlan
      .agencyDiscipline .agencyDiscipline agencyDiscipline_every_paragraph (.ca32470 inquiryExample)
  | .ca40210 => interpretationOf library agencyDisciplineCode agencyDisciplinePlan
      .agencyDiscipline .agencyDiscipline agencyDiscipline_every_paragraph (.ca40210 inquiryExample)
  | .ca41170 => interpretationOf library agencyDisciplineCode agencyDisciplinePlan
      .agencyDiscipline .agencyDiscipline agencyDiscipline_every_paragraph (.ca41170 inquiryExample)
  | .ca43521 => interpretationOf library agencyDisciplineCode agencyDisciplinePlan
      .agencyDiscipline .agencyDiscipline agencyDiscipline_every_paragraph (.ca43521 inquiryExample)
  | .ca45866 => interpretationOf library agencyDisciplineCode agencyDisciplinePlan
      .agencyDiscipline .agencyDiscipline agencyDiscipline_every_paragraph (.ca45866 inquiryExample)
  | .ca50156x10 => interpretationOf library agencyDisciplineCode agencyDisciplinePlan
      .agencyDiscipline .agencyDiscipline agencyDiscipline_every_paragraph (.ca50156x10 inquiryExample)
  | .ca55331 => interpretationOf library agencyDisciplineCode agencyDisciplinePlan
      .agencyDiscipline .agencyDiscipline agencyDiscipline_every_paragraph (.ca55331 inquiryExample)
  | .ca8270 => interpretationOf library agencyDisciplineCode agencyDisciplinePlan
      .agencyDiscipline .agencyDiscipline agencyDiscipline_every_paragraph (.ca8270 inquiryExample)
  | .ca60631 => interpretationOf library agencyDisciplineCode agencyDisciplinePlan
      .agencyDiscipline .agencyDiscipline agencyDiscipline_every_paragraph (.ca60631 inquiryExample)
  | .ca46621 => interpretationOf library agencyDisciplineCode agencyDisciplinePlan
      .agencyDiscipline .agencyDiscipline agencyDiscipline_every_paragraph (.ca46621 inquiryExample)
  | .ca9270 => interpretationOf library agencyDisciplineCode agencyDisciplinePlan
      .agencyDiscipline .agencyDiscipline agencyDiscipline_every_paragraph (.ca9270 inquiryExample)
  | .ca21014 => interpretationOf library agencyDisciplineCode agencyDisciplinePlan
      .agencyDiscipline .agencyDiscipline agencyDiscipline_every_paragraph (.ca21014 inquiryExample)
  | .ca30353 => interpretationOf library excisePartnershipCode excisePartnershipPlan
      .excisePartnership .excisePartnership excisePartnership_every_paragraph (.ca30353 ⟨.permitApplication,true,true⟩)
  | .ca32388 => interpretationOf library excisePartnershipCode excisePartnershipPlan
      .excisePartnership .excisePartnership excisePartnership_every_paragraph (.ca32388 ⟨.permitApplication,true,true⟩)
  | .ca40166 => interpretationOf library excisePartnershipCode excisePartnershipPlan
      .excisePartnership .excisePartnership excisePartnership_every_paragraph (.ca40166 ⟨.permitApplication,true,true⟩)
  | .ca41127x5 => interpretationOf library excisePartnershipCode excisePartnershipPlan
      .excisePartnership .excisePartnership excisePartnership_every_paragraph (.ca41127x5 ⟨.permitApplication,true,true⟩)
  | .ca43447 => interpretationOf library excisePartnershipCode excisePartnershipPlan
      .excisePartnership .excisePartnership excisePartnership_every_paragraph (.ca43447 ⟨.permitApplication,true,true⟩)
  | .ca45608 => interpretationOf library excisePartnershipCode excisePartnershipPlan
      .excisePartnership .excisePartnership excisePartnership_every_paragraph (.ca45608 ⟨.permitApplication,true,true⟩)
  | .ca46463 => interpretationOf library excisePartnershipCode excisePartnershipPlan
      .excisePartnership .excisePartnership excisePartnership_every_paragraph (.ca46463 ⟨.permitApplication,true,true⟩)
  | .ca50138x5 => interpretationOf library excisePartnershipCode excisePartnershipPlan
      .excisePartnership .excisePartnership excisePartnership_every_paragraph (.ca50138x5 ⟨.permitApplication,true,true⟩)
  | .ca55208 => interpretationOf library excisePartnershipCode excisePartnershipPlan
      .excisePartnership .excisePartnership excisePartnership_every_paragraph (.ca55208 ⟨.permitApplication,true,true⟩)
  | .ca60492 => interpretationOf library excisePartnershipCode excisePartnershipPlan
      .excisePartnership .excisePartnership excisePartnership_every_paragraph (.ca60492 ⟨.permitApplication,true,true⟩)
  | .ca7983 => interpretationOf library excisePartnershipCode excisePartnershipPlan
      .excisePartnership .excisePartnership excisePartnership_every_paragraph (.ca7983 ⟨.permitApplication,true,true⟩)
  | .ca9032 => interpretationOf library excisePartnershipCode excisePartnershipPlan
      .excisePartnership .excisePartnership excisePartnership_every_paragraph (.ca9032 ⟨.permitApplication,true,true⟩)
  | .ca38576 => interpretationOf library excisePartnershipCode excisePartnershipPlan
      .excisePartnership .excisePartnership excisePartnership_every_paragraph (.ca38576 ⟨.timberOwnerRegistration,true,true⟩)
  | .ca30459x3 => interpretationOf library exciseLevyAdjustmentCode exciseLevyAdjustmentPlan
      .exciseLevyAdjustment .exciseLevyAdjustment exciseLevyAdjustment_every_paragraph (.ca30459x3 ⟨true,true,2000,2101⟩)
  | .ca32473 => interpretationOf library exciseLevyAdjustmentCode exciseLevyAdjustmentPlan
      .exciseLevyAdjustment .exciseLevyAdjustment exciseLevyAdjustment_every_paragraph (.ca32473 ⟨true,true,2000,2101⟩)
  | .ca40213 => interpretationOf library exciseLevyAdjustmentCode exciseLevyAdjustmentPlan
      .exciseLevyAdjustment .exciseLevyAdjustment exciseLevyAdjustment_every_paragraph (.ca40213 ⟨true,true,2000,2101⟩)
  | .ca41173 => interpretationOf library exciseLevyAdjustmentCode exciseLevyAdjustmentPlan
      .exciseLevyAdjustment .exciseLevyAdjustment exciseLevyAdjustment_every_paragraph (.ca41173 ⟨true,true,2000,2101⟩)
  | .ca43524 => interpretationOf library exciseLevyAdjustmentCode exciseLevyAdjustmentPlan
      .exciseLevyAdjustment .exciseLevyAdjustment exciseLevyAdjustment_every_paragraph (.ca43524 ⟨true,true,2000,2101⟩)
  | .ca45869 => interpretationOf library exciseLevyAdjustmentCode exciseLevyAdjustmentPlan
      .exciseLevyAdjustment .exciseLevyAdjustment exciseLevyAdjustment_every_paragraph (.ca45869 ⟨true,true,2000,2101⟩)
  | .ca46624 => interpretationOf library exciseLevyAdjustmentCode exciseLevyAdjustmentPlan
      .exciseLevyAdjustment .exciseLevyAdjustment exciseLevyAdjustment_every_paragraph (.ca46624 ⟨true,true,2000,2101⟩)
  | .ca50156x13 => interpretationOf library exciseLevyAdjustmentCode exciseLevyAdjustmentPlan
      .exciseLevyAdjustment .exciseLevyAdjustment exciseLevyAdjustment_every_paragraph (.ca50156x13 ⟨true,true,2000,2101⟩)
  | .ca8273 => interpretationOf library exciseLevyAdjustmentCode exciseLevyAdjustmentPlan
      .exciseLevyAdjustment .exciseLevyAdjustment exciseLevyAdjustment_every_paragraph (.ca8273 ⟨true,true,2000,2101⟩)
  | .ca9273 => interpretationOf library exciseLevyAdjustmentCode exciseLevyAdjustmentPlan
      .exciseLevyAdjustment .exciseLevyAdjustment exciseLevyAdjustment_every_paragraph (.ca9273 ⟨true,true,2000,2101⟩)
  | .ca55334 => interpretationOf library exciseLevyAdjustmentCode exciseLevyAdjustmentPlan
      .exciseLevyAdjustment .exciseLevyAdjustment exciseLevyAdjustment_every_paragraph (.ca55334 ⟨true,true,2000,2101⟩)
  | .ca60633 => interpretationOf library exciseLevyAdjustmentCode exciseLevyAdjustmentPlan
      .exciseLevyAdjustment .exciseLevyAdjustment exciseLevyAdjustment_every_paragraph (.ca60633 ⟨true,true,2000,2101⟩)
  | .ca11253x5 => interpretationOf library installmentStatementCode installmentStatementPlan
      .installmentStatement .installmentStatement installmentStatement_every_paragraph (.ca11253x5 ⟨⟨2025,12,31⟩,"11253",true,10000,[2000,3000],5000⟩)
  | .ca38504x5 => interpretationOf library installmentStatementCode installmentStatementPlan
      .installmentStatement .installmentStatement installmentStatement_every_paragraph (.ca38504x5 ⟨⟨2025,12,31⟩,"38504",true,10000,[2000,3000],5000⟩)
  | .ca41127x7 => interpretationOf library installmentStatementCode installmentStatementPlan
      .installmentStatement .installmentStatement installmentStatement_every_paragraph (.ca41127x7 ⟨⟨2025,12,31⟩,"41127.6",true,10000,[2000,3000],5000⟩)
  | .ca43448x5 => interpretationOf library installmentStatementCode installmentStatementPlan
      .installmentStatement .installmentStatement installmentStatement_every_paragraph (.ca43448x5 ⟨⟨2025,12,31⟩,"43448",true,10000,[2000,3000],5000⟩)
  | .ca45609x5 => interpretationOf library installmentStatementCode installmentStatementPlan
      .installmentStatement .installmentStatement installmentStatement_every_paragraph (.ca45609x5 ⟨⟨2025,12,31⟩,"45609",true,10000,[2000,3000],5000⟩)
  | .ca46464x5 => interpretationOf library installmentStatementCode installmentStatementPlan
      .installmentStatement .installmentStatement installmentStatement_every_paragraph (.ca46464x5 ⟨⟨2025,12,31⟩,"46464",true,10000,[2000,3000],5000⟩)
  | .ca50138x7 => interpretationOf library installmentStatementCode installmentStatementPlan
      .installmentStatement .installmentStatement installmentStatement_every_paragraph (.ca50138x7 ⟨⟨2025,12,31⟩,"50138.6",true,10000,[2000,3000],5000⟩)
  | .ca55209x5 => interpretationOf library installmentStatementCode installmentStatementPlan
      .installmentStatement .installmentStatement installmentStatement_every_paragraph (.ca55209x5 ⟨⟨2025,12,31⟩,"55209",true,10000,[2000,3000],5000⟩)
  | .ca60493x5 => interpretationOf library installmentStatementCode installmentStatementPlan
      .installmentStatement .installmentStatement installmentStatement_every_paragraph (.ca60493x5 ⟨⟨2025,12,31⟩,"60493",true,10000,[2000,3000],5000⟩)
  | .ca9033x5 => interpretationOf library installmentStatementCode installmentStatementPlan
      .installmentStatement .installmentStatement installmentStatement_every_paragraph (.ca9033x5 ⟨⟨2025,12,31⟩,"9033",true,10000,[2000,3000],5000⟩)
  | .ca30354x5 => interpretationOf library installmentStatementCode installmentStatementPlan
      .installmentStatement .installmentStatement installmentStatement_every_paragraph (.ca30354x5 ⟨⟨2025,12,31⟩,"30354",true,10000,[2000,3000],5000⟩)
  | .ca32389x5 => interpretationOf library installmentStatementCode installmentStatementPlan
      .installmentStatement .installmentStatement installmentStatement_every_paragraph (.ca32389x5 ⟨⟨2025,12,31⟩,"32389",true,10000,[2000,3000],5000⟩)
  | .ca40167x5 => interpretationOf library installmentStatementCode installmentStatementPlan
      .installmentStatement .installmentStatement installmentStatement_every_paragraph (.ca40167x5 ⟨⟨2025,12,31⟩,"40167",true,10000,[2000,3000],5000⟩)
  | .ca30354x7 => interpretationOf library costOfCollectionCode costOfCollectionPlan
      .costOfCollection .costOfCollection costOfCollection_every_paragraph (.ca30354x7 ordinaryDemand)
  | .ca32390 => interpretationOf library costOfCollectionCode costOfCollectionPlan
      .costOfCollection .costOfCollection costOfCollection_every_paragraph (.ca32390 ordinaryDemand)
  | .ca38577 => interpretationOf library costOfCollectionCode costOfCollectionPlan
      .costOfCollection .costOfCollection costOfCollection_every_paragraph (.ca38577 ordinaryDemand)
  | .ca43449 => interpretationOf library costOfCollectionCode costOfCollectionPlan
      .costOfCollection .costOfCollection costOfCollection_every_paragraph (.ca43449 ordinaryDemand)
  | .ca60495 => interpretationOf library costOfCollectionCode costOfCollectionPlan
      .costOfCollection .costOfCollection costOfCollection_every_paragraph (.ca60495 ordinaryDemand)
  | .ca9035 => interpretationOf library costOfCollectionCode costOfCollectionPlan
      .costOfCollection .costOfCollection costOfCollection_every_paragraph (.ca9035 ordinaryDemand)
  | .ca45610 => interpretationOf library costOfCollectionCode costOfCollectionPlan
      .costOfCollection .costOfCollection costOfCollection_every_paragraph (.ca45610 ordinaryDemand)
  | .ca46466 => interpretationOf library costOfCollectionCode costOfCollectionPlan
      .costOfCollection .costOfCollection costOfCollection_every_paragraph (.ca46466 ordinaryDemand)
  | .ca50138x8 => interpretationOf library costOfCollectionCode costOfCollectionPlan
      .costOfCollection .costOfCollection costOfCollection_every_paragraph (.ca50138x8 ordinaryDemand)
  | .ca55211 => interpretationOf library costOfCollectionCode costOfCollectionPlan
      .costOfCollection .costOfCollection costOfCollection_every_paragraph (.ca55211 ordinaryDemand)
  | .ca40168 => interpretationOf library costOfCollectionCode costOfCollectionPlan
      .costOfCollection .costOfCollection costOfCollection_every_paragraph (.ca40168 ordinaryDemand)
  | .ca41127x8 => interpretationOf library costOfCollectionCode costOfCollectionPlan
      .costOfCollection .costOfCollection costOfCollection_every_paragraph (.ca41127x8 ordinaryDemand)
  | .ca11534 => interpretationOf library costOfCollectionCode costOfCollectionPlan
      .costOfCollection .costOfCollection costOfCollection_every_paragraph (.ca11534 ordinaryDemand)

def catalog : List Code := [
  .ca30458x8, .ca32468, .ca43519, .ca45864, .ca46619,
  .ca50156x8, .ca55329, .ca60629, .ca8268, .ca9268,
  .ca41168, .ca21011, .ca30458x4, .ca32464, .ca40204,
  .ca60625, .ca8264, .ca9264, .ca43515, .ca55325,
  .ca45860, .ca50156x4, .ca41164, .ca46615, .ca21007,
  .ca30458x2, .ca32462, .ca60623, .ca8262, .ca9262,
  .ca43513, .ca55323, .ca45858, .ca46613, .ca40202,
  .ca41162, .ca50156x2, .ca21005, .ca21001, .ca21002,
  .ca21003x1, .ca21003x5, .ca21006, .ca21004, .ca21015,
  .ca21023, .ca21024, .ca21025, .ca21026, .ca21027,
  .ca30459, .ca32470, .ca40210, .ca41170, .ca43521,
  .ca45866, .ca50156x10, .ca55331, .ca8270, .ca60631,
  .ca46621, .ca9270, .ca21014, .ca30353, .ca32388,
  .ca40166, .ca41127x5, .ca43447, .ca45608, .ca46463,
  .ca50138x5, .ca55208, .ca60492, .ca7983, .ca9032,
  .ca38576, .ca30459x3, .ca32473, .ca40213, .ca41173,
  .ca43524, .ca45869, .ca46624, .ca50156x13, .ca8273,
  .ca9273, .ca55334, .ca60633, .ca11253x5, .ca38504x5,
  .ca41127x7, .ca43448x5, .ca45609x5, .ca46464x5, .ca50138x7,
  .ca55209x5, .ca60493x5, .ca9033x5, .ca30354x5, .ca32389x5,
  .ca40167x5, .ca30354x7, .ca32390, .ca38577, .ca43449,
  .ca60495, .ca9035, .ca45610, .ca46466, .ca50138x8,
  .ca55211, .ca40168, .ca41127x8, .ca11534]
end TaxLaw.StateProcedureConferenceRightsLaw
