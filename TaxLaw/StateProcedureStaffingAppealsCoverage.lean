import TaxLaw.StateProcedureStaffingAppealsRules
namespace TaxLaw.StateProcedureStaffingAppealsLaw
open Lean
open TaxLaw.StateProcedureLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def staffingAppealsCode : StaffingAppealsQuestion → Code
  | .ca1622x1 .. => .ca1622x1
  | .ca1622x2 .. => .ca1622x2
  | .ca1623 .. => .ca1623
  | .ca1624 .. => .ca1624
  | .ca1624x1 .. => .ca1624x1
  | .ca1624x05 .. => .ca1624x05
  | .ca1624x01 .. => .ca1624x01
  | .ca1624x02 .. => .ca1624x02
  | .ca1612x7 .. => .ca1612x7
  | .ca1622x6 .. => .ca1622x6
  | .ca1750 .. => .ca1750
  | .ca1752 .. => .ca1752
  | .ca1753x1 .. => .ca1753x1
  | .ca1754 .. => .ca1754
  | .ca1755x1 .. => .ca1755x1

theorem staffingAppeals_every_paragraph (x : StaffingAppealsQuestion) :
    coveredRows (staffingAppealsPlan x) (staffingAppealsCode x).words ∧
    consequence ⟨staffingAppealsCode x,some true,.staffingAppeals x⟩ = .effect (.staffingAppeals (decidePlan (staffingAppealsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def appealReferralsCode : AppealReferralsQuestion → Code
  | .ca1637 .. => .ca1637
  | .ca1640x1 .. => .ca1640x1
  | .ca1641x1 .. => .ca1641x1
  | .ca1641x5 .. => .ca1641x5
  | .ca1642 .. => .ca1642
  | .ca1643 .. => .ca1643
  | .ca1645 .. => .ca1645
  | .ca1646 .. => .ca1646
  | .ca1817 .. => .ca1817
  | .ca1840 .. => .ca1840
  | .ca2131 .. => .ca2131
  | .ca2132 .. => .ca2132
  | .ca2133 .. => .ca2133

theorem appealReferrals_every_paragraph (x : AppealReferralsQuestion) :
    coveredRows (appealReferralsPlan x) (appealReferralsCode x).words ∧
    consequence ⟨appealReferralsCode x,some true,.appealReferrals x⟩ = .effect (.appealReferrals (decidePlan (appealReferralsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def countyProfessionalsCode : CountyProfessionalsQuestion → Code
  | .ca670 .. => .ca670
  | .ca671 .. => .ca671
  | .ca672 .. => .ca672
  | .ca674 .. => .ca674
  | .ca675 .. => .ca675
  | .ca676 .. => .ca676
  | .ca1717x1 .. => .ca1717x1
  | .ca681 .. => .ca681

theorem countyProfessionals_every_paragraph (x : CountyProfessionalsQuestion) :
    coveredRows (countyProfessionalsPlan x) (countyProfessionalsCode x).words ∧
    consequence ⟨countyProfessionalsCode x,some true,.countyProfessionals x⟩ = .effect (.countyProfessionals (decidePlan (countyProfessionalsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def centralAssessmentCode : CentralAssessmentQuestion → Code
  | .ca721x5 .. => .ca721x5
  | .ca722x5 .. => .ca722x5
  | .ca733 .. => .ca733
  | .ca744 .. => .ca744
  | .ca759 .. => .ca759
  | .ca755 .. => .ca755
  | .ca756 .. => .ca756
  | .ca760 .. => .ca760
  | .ca826 .. => .ca826
  | .ca830 .. => .ca830
  | .ca830x1 .. => .ca830x1
  | .ca833 .. => .ca833
  | .ca863 .. => .ca863
  | .ca864 .. => .ca864
  | .ca867 .. => .ca867

theorem centralAssessment_every_paragraph (x : CentralAssessmentQuestion) :
    coveredRows (centralAssessmentPlan x) (centralAssessmentCode x).words ∧
    consequence ⟨centralAssessmentCode x,some true,.centralAssessment x⟩ = .effect (.centralAssessment (decidePlan (centralAssessmentPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def physicalAssetBasisCode : PhysicalAssetBasisQuestion → Code
  | .ca988 .. => .ca988
  | .ca995 .. => .ca995
  | .ca995x2 .. => .ca995x2
  | .ca997 .. => .ca997
  | .ca994 .. => .ca994
  | .ca996 .. => .ca996
  | .ca998 .. => .ca998
  | .ca1254 .. => .ca1254
  | .ca1365 .. => .ca1365
  | .ca401x10 .. => .ca401x10

theorem physicalAssetBasis_every_paragraph (x : PhysicalAssetBasisQuestion) :
    coveredRows (physicalAssetBasisPlan x) (physicalAssetBasisCode x).words ∧
    consequence ⟨physicalAssetBasisCode x,some true,.physicalAssetBasis x⟩ = .effect (.physicalAssetBasis (decidePlan (physicalAssetBasisPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def allocatedAircraftCode : AllocatedAircraftQuestion → Code
  | .ca1152v20193332 .. => .ca1152v20193332
  | .ca1152v20193333 .. => .ca1152v20193333
  | .ca1154 .. => .ca1154
  | .ca1155 .. => .ca1155
  | .ca1157 .. => .ca1157
  | .ca1153x5 .. => .ca1153x5
  | .ca1160 .. => .ca1160
  | .ca1161 .. => .ca1161
  | .ca1162 .. => .ca1162

theorem allocatedAircraft_every_paragraph (x : AllocatedAircraftQuestion) :
    coveredRows (allocatedAircraftPlan x) (allocatedAircraftCode x).words ∧
    consequence ⟨allocatedAircraftCode x,some true,.allocatedAircraft x⟩ = .effect (.allocatedAircraft (decidePlan (allocatedAircraftPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def pastAircraftMarketsCode : PastAircraftMarketsQuestion → Code
  | .ca401x15 .. => .ca401x15
  | .ca401x17 .. => .ca401x17

theorem pastAircraftMarkets_every_paragraph (x : PastAircraftMarketsQuestion) :
    coveredRows (pastAircraftMarketsPlan x) (pastAircraftMarketsCode x).words ∧
    consequence ⟨pastAircraftMarketsCode x,some true,.pastAircraftMarkets x⟩ = .effect (.pastAircraftMarkets (decidePlan (pastAircraftMarketsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def assessorDisclosureCode : AssessorDisclosureQuestion → Code
  | .ca408 .. => .ca408
  | .ca409 .. => .ca409
  | .ca408x2 .. => .ca408x2
  | .ca408x3 .. => .ca408x3
  | .ca408x4 .. => .ca408x4
  | .ca408x1 .. => .ca408x1

theorem assessorDisclosure_every_paragraph (x : AssessorDisclosureQuestion) :
    coveredRows (assessorDisclosurePlan x) (assessorDisclosureCode x).words ∧
    consequence ⟨assessorDisclosureCode x,some true,.assessorDisclosure x⟩ = .effect (.assessorDisclosure (decidePlan (assessorDisclosurePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def localAnnualStatementsCode : LocalAnnualStatementsQuestion → Code
  | .ca441 .. => .ca441
  | .ca463 .. => .ca463
  | .ca441x5 .. => .ca441x5
  | .ca442 .. => .ca442
  | .ca443 .. => .ca443
  | .ca452 .. => .ca452
  | .ca454 .. => .ca454
  | .ca462 .. => .ca462
  | .ca470 .. => .ca470
  | .ca465 .. => .ca465
  | .ca467 .. => .ca467

theorem localAnnualStatements_every_paragraph (x : LocalAnnualStatementsQuestion) :
    coveredRows (localAnnualStatementsPlan x) (localAnnualStatementsCode x).words ∧
    consequence ⟨localAnnualStatementsCode x,some true,.localAnnualStatements x⟩ = .effect (.localAnnualStatements (decidePlan (localAnnualStatementsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def countyAuditSelectionCode : CountyAuditSelectionQuestion → Code
  | .ca469 .. => .ca469

theorem countyAuditSelection_every_paragraph (x : CountyAuditSelectionQuestion) :
    coveredRows (countyAuditSelectionPlan x) (countyAuditSelectionCode x).words ∧
    consequence ⟨countyAuditSelectionCode x,some true,.countyAuditSelection x⟩ = .effect (.countyAuditSelection (decidePlan (countyAuditSelectionPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def recordingTransfersCode : RecordingTransfersQuestion → Code
  | .ca480 .. => .ca480
  | .ca480x3 .. => .ca480x3
  | .ca480x4 .. => .ca480x4
  | .ca480x1 .. => .ca480x1
  | .ca480x2 .. => .ca480x2
  | .ca480x5 .. => .ca480x5
  | .ca480x6 .. => .ca480x6
  | .ca480x7 .. => .ca480x7
  | .ca480x8 .. => .ca480x8
  | .ca482 .. => .ca482
  | .ca483 .. => .ca483

theorem recordingTransfers_every_paragraph (x : RecordingTransfersQuestion) :
    coveredRows (recordingTransfersPlan x) (recordingTransfersCode x).words ∧
    consequence ⟨recordingTransfersCode x,some true,.recordingTransfers x⟩ = .effect (.recordingTransfers (decidePlan (recordingTransfersPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def localEscapedPropertyCode : LocalEscapedPropertyQuestion → Code
  | .ca531 .. => .ca531
  | .ca531x6 .. => .ca531x6
  | .ca531x2 .. => .ca531x2
  | .ca531x7 .. => .ca531x7
  | .ca532x2 .. => .ca532x2
  | .ca568 .. => .ca568
  | .ca531x8 .. => .ca531x8
  | .ca532 .. => .ca532
  | .ca532x1 .. => .ca532x1
  | .ca534 .. => .ca534
  | .ca536 .. => .ca536
  | .ca538 .. => .ca538

theorem localEscapedProperty_every_paragraph (x : LocalEscapedPropertyQuestion) :
    coveredRows (localEscapedPropertyPlan x) (localEscapedPropertyCode x).words ∧
    consequence ⟨localEscapedPropertyCode x,some true,.localEscapedProperty x⟩ = .effect (.localEscapedProperty (decidePlan (localEscapedPropertyPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .ca1622x1 => interpretationOf library staffingAppealsCode staffingAppealsPlan
      .staffingAppeals .staffingAppeals staffingAppeals_every_paragraph (.ca1622x1 appointedSupervisor)
  | .ca1622x2 => interpretationOf library staffingAppealsCode staffingAppealsPlan
      .staffingAppeals .staffingAppeals staffingAppeals_every_paragraph (.ca1622x2 appointedSupervisor)
  | .ca1623 => interpretationOf library staffingAppealsCode staffingAppealsPlan
      .staffingAppeals .staffingAppeals staffingAppeals_every_paragraph (.ca1623 appointedSupervisor)
  | .ca1624 => interpretationOf library staffingAppealsCode staffingAppealsPlan
      .staffingAppeals .staffingAppeals staffingAppeals_every_paragraph (.ca1624 {localCandidate with candidate := TaxLaw.CountyEqualization.member 199999})
  | .ca1624x1 => interpretationOf library staffingAppealsCode staffingAppealsPlan
      .staffingAppeals .staffingAppeals staffingAppeals_every_paragraph (.ca1624x1 localCandidate)
  | .ca1624x05 => interpretationOf library staffingAppealsCode staffingAppealsPlan
      .staffingAppeals .staffingAppeals staffingAppeals_every_paragraph (.ca1624x05 localCandidate)
  | .ca1624x01 => interpretationOf library staffingAppealsCode staffingAppealsPlan
      .staffingAppeals .staffingAppeals staffingAppeals_every_paragraph (.ca1624x01 noticeToMember)
  | .ca1624x02 => interpretationOf library staffingAppealsCode staffingAppealsPlan
      .staffingAppeals .staffingAppeals staffingAppeals_every_paragraph (.ca1624x02 noticeToMember)
  | .ca1612x7 => interpretationOf library staffingAppealsCode staffingAppealsPlan
      .staffingAppeals .staffingAppeals staffingAppeals_every_paragraph (.ca1612x7 ⟨.clerkEmployee,true,true,true,false,true,List.replicate 3 localCandidate⟩)
  | .ca1622x6 => interpretationOf library staffingAppealsCode staffingAppealsPlan
      .staffingAppeals .staffingAppeals staffingAppeals_every_paragraph (.ca1622x6 ⟨.clerkEmployee,true,true,true,false,true,List.replicate 3 localCandidate⟩)
  | .ca1750 => interpretationOf library staffingAppealsCode staffingAppealsPlan
      .staffingAppeals .staffingAppeals staffingAppeals_every_paragraph (.ca1750 jointHearingExample)
  | .ca1752 => interpretationOf library staffingAppealsCode staffingAppealsPlan
      .staffingAppeals .staffingAppeals staffingAppeals_every_paragraph (.ca1752 jointHearingExample)
  | .ca1753x1 => interpretationOf library staffingAppealsCode staffingAppealsPlan
      .staffingAppeals .staffingAppeals staffingAppeals_every_paragraph (.ca1753x1 jointHearingExample)
  | .ca1754 => interpretationOf library staffingAppealsCode staffingAppealsPlan
      .staffingAppeals .staffingAppeals staffingAppeals_every_paragraph (.ca1754 jointHearingExample)
  | .ca1755x1 => interpretationOf library staffingAppealsCode staffingAppealsPlan
      .staffingAppeals .staffingAppeals staffingAppeals_every_paragraph (.ca1755x1 jointHearingExample)
  | .ca1637 => interpretationOf library appealReferralsCode appealReferralsPlan
      .appealReferrals .appealReferrals appealReferrals_every_paragraph (.ca1637 officerIllustration)
  | .ca1640x1 => interpretationOf library appealReferralsCode appealReferralsPlan
      .appealReferrals .appealReferrals appealReferrals_every_paragraph (.ca1640x1 officerIllustration)
  | .ca1641x1 => interpretationOf library appealReferralsCode appealReferralsPlan
      .appealReferrals .appealReferrals appealReferrals_every_paragraph (.ca1641x1 officerIllustration)
  | .ca1641x5 => interpretationOf library appealReferralsCode appealReferralsPlan
      .appealReferrals .appealReferrals appealReferrals_every_paragraph (.ca1641x5 {officerIllustration with resolution1641_5Votes := 3})
  | .ca1642 => interpretationOf library appealReferralsCode appealReferralsPlan
      .appealReferrals .appealReferrals appealReferrals_every_paragraph (.ca1642 miningIllustration)
  | .ca1643 => interpretationOf library appealReferralsCode appealReferralsPlan
      .appealReferrals .appealReferrals appealReferrals_every_paragraph (.ca1643 miningIllustration)
  | .ca1645 => interpretationOf library appealReferralsCode appealReferralsPlan
      .appealReferrals .appealReferrals appealReferrals_every_paragraph (.ca1645 miningIllustration)
  | .ca1646 => interpretationOf library appealReferralsCode appealReferralsPlan
      .appealReferrals .appealReferrals appealReferrals_every_paragraph (.ca1646 ⟨[[7350000],[170000]],true,true,true,[⟨7350000,170000,[10000],true,false,true,false⟩]⟩)
  | .ca1817 => interpretationOf library appealReferralsCode appealReferralsPlan
      .appealReferrals .appealReferrals appealReferrals_every_paragraph (.ca1817 (2025,[(54000000,60000000),(117000000,180000000)]))
  | .ca1840 => interpretationOf library appealReferralsCode appealReferralsPlan
      .appealReferrals .appealReferrals appealReferrals_every_paragraph (.ca1840 ⟨true,2025,none,true,some ⟨2025,12,1⟩,true,⟨2025,12,5⟩,[]⟩)
  | .ca2131 => interpretationOf library appealReferralsCode appealReferralsPlan
      .appealReferrals .appealReferrals appealReferrals_every_paragraph (.ca2131 districtOpt)
  | .ca2132 => interpretationOf library appealReferralsCode appealReferralsPlan
      .appealReferrals .appealReferrals appealReferrals_every_paragraph (.ca2132 districtOpt)
  | .ca2133 => interpretationOf library appealReferralsCode appealReferralsPlan
      .appealReferrals .appealReferrals appealReferrals_every_paragraph (.ca2133 districtOpt)
  | .ca670 => interpretationOf library countyProfessionalsCode countyProfessionalsPlan
      .countyProfessionals .countyProfessionals countyProfessionals_every_paragraph (.ca670 certifiedEmployee)
  | .ca671 => interpretationOf library countyProfessionalsCode countyProfessionalsPlan
      .countyProfessionals .countyProfessionals countyProfessionals_every_paragraph (.ca671 certifiedEmployee)
  | .ca672 => interpretationOf library countyProfessionalsCode countyProfessionalsPlan
      .countyProfessionals .countyProfessionals countyProfessionals_every_paragraph (.ca672 certifiedEmployee)
  | .ca674 => interpretationOf library countyProfessionalsCode countyProfessionalsPlan
      .countyProfessionals .countyProfessionals countyProfessionals_every_paragraph (.ca674 certifiedEmployee)
  | .ca675 => interpretationOf library countyProfessionalsCode countyProfessionalsPlan
      .countyProfessionals .countyProfessionals countyProfessionals_every_paragraph (.ca675 certifiedEmployee)
  | .ca676 => interpretationOf library countyProfessionalsCode countyProfessionalsPlan
      .countyProfessionals .countyProfessionals countyProfessionals_every_paragraph (.ca676 certifiedEmployee)
  | .ca1717x1 => interpretationOf library countyProfessionalsCode countyProfessionalsPlan
      .countyProfessionals .countyProfessionals countyProfessionals_every_paragraph (.ca1717x1 certifiedEmployee)
  | .ca681 => interpretationOf library countyProfessionalsCode countyProfessionalsPlan
      .countyProfessionals .countyProfessionals countyProfessionals_every_paragraph (.ca681 ⟨true,2,true,true,true,false,true,some ⟨2025,1,1⟩,some ⟨2025,3,31⟩,some ⟨2025,4,1⟩⟩)
  | .ca721x5 => interpretationOf library centralAssessmentCode centralAssessmentPlan
      .centralAssessment .centralAssessment centralAssessment_every_paragraph (.ca721x5 ⟨2025,50000,true,false,true,false⟩)
  | .ca722x5 => interpretationOf library centralAssessmentCode centralAssessmentPlan
      .centralAssessment .centralAssessment centralAssessment_every_paragraph (.ca722x5 (2025,⟨2025,1,1⟩,true,false,false))
  | .ca733 => interpretationOf library centralAssessmentCode centralAssessmentPlan
      .centralAssessment .centralAssessment centralAssessment_every_paragraph (.ca733 contestedUtility)
  | .ca744 => interpretationOf library centralAssessmentCode centralAssessmentPlan
      .centralAssessment .centralAssessment centralAssessment_every_paragraph (.ca744 contestedUtility)
  | .ca759 => interpretationOf library centralAssessmentCode centralAssessmentPlan
      .centralAssessment .centralAssessment centralAssessment_every_paragraph (.ca759 {contestedUtility with kind := .escaped ⟨2025,7,22⟩, formalPetition := none})
  | .ca755 => interpretationOf library centralAssessmentCode centralAssessmentPlan
      .centralAssessment .centralAssessment centralAssessment_every_paragraph (.ca755 ⟨2025,false,some ⟨2025,1,1⟩,true,false,true,[15200000],[450000],[7400000],[600000]⟩)
  | .ca756 => interpretationOf library centralAssessmentCode centralAssessmentPlan
      .centralAssessment .centralAssessment centralAssessment_every_paragraph (.ca756 ⟨2025,false,some ⟨2025,1,1⟩,true,false,true,[15200000],[450000],[7400000],[600000]⟩)
  | .ca760 => interpretationOf library centralAssessmentCode centralAssessmentPlan
      .centralAssessment .centralAssessment centralAssessment_every_paragraph (.ca760 ⟨true,⟨2025,3,1⟩,⟨2025,4,30⟩,true,true,true,true,350000,35000,10400,3700⟩)
  | .ca826 => interpretationOf library centralAssessmentCode centralAssessmentPlan
      .centralAssessment .centralAssessment centralAssessment_every_paragraph (.ca826 generationStatement)
  | .ca830 => interpretationOf library centralAssessmentCode centralAssessmentPlan
      .centralAssessment .centralAssessment centralAssessment_every_paragraph (.ca830 generationStatement)
  | .ca830x1 => interpretationOf library centralAssessmentCode centralAssessmentPlan
      .centralAssessment .centralAssessment centralAssessment_every_paragraph (.ca830x1 generationStatement)
  | .ca833 => interpretationOf library centralAssessmentCode centralAssessmentPlan
      .centralAssessment .centralAssessment centralAssessment_every_paragraph (.ca833 ⟨false,true,true,.correspondingTaxOfficial,true,false,false,true,true,true,true,true,true⟩)
  | .ca863 => interpretationOf library centralAssessmentCode centralAssessmentPlan
      .centralAssessment .centralAssessment centralAssessment_every_paragraph (.ca863 escapedEnergy)
  | .ca864 => interpretationOf library centralAssessmentCode centralAssessmentPlan
      .centralAssessment .centralAssessment centralAssessment_every_paragraph (.ca864 ⟨[escapedEnergy],true,[⟨2021,⟨2021,5,25⟩,⟨2025,3,7⟩,⟨2025,4,9⟩,[],true,60000,true⟩],2024,false,10100⟩)
  | .ca867 => interpretationOf library centralAssessmentCode centralAssessmentPlan
      .centralAssessment .centralAssessment centralAssessment_every_paragraph (.ca867 ⟨true,⟨2025,3,7⟩,⟨2025,4,9⟩,some ⟨2024,9,10⟩,some ⟨2025,7,10⟩,true,true,true,false,true,true⟩)
  | .ca988 => interpretationOf library physicalAssetBasisCode physicalAssetBasisPlan
      .physicalAssetBasis .physicalAssetBasis physicalAssetBasis_every_paragraph (.ca988 {recordedAsset with motionPicture := true, soundActionOrCopies := true, computerInstructionsProcessOrDocumentation := false})
  | .ca995 => interpretationOf library physicalAssetBasisCode physicalAssetBasisPlan
      .physicalAssetBasis .physicalAssetBasis physicalAssetBasis_every_paragraph (.ca995 recordedAsset)
  | .ca995x2 => interpretationOf library physicalAssetBasisCode physicalAssetBasisPlan
      .physicalAssetBasis .physicalAssetBasis physicalAssetBasis_every_paragraph (.ca995x2 recordedAsset)
  | .ca997 => interpretationOf library physicalAssetBasisCode physicalAssetBasisPlan
      .physicalAssetBasis .physicalAssetBasis physicalAssetBasis_every_paragraph (.ca997 {recordedAsset with businessOrProfessionalRecord := true, computerInstructionsProcessOrDocumentation := false})
  | .ca994 => interpretationOf library physicalAssetBasisCode physicalAssetBasisPlan
      .physicalAssetBasis .physicalAssetBasis physicalAssetBasis_every_paragraph (.ca994 ⟨false,false,true,true,true,false,2025,⟨2024,12,28⟩,⟨2025,1,1⟩,7300,31000⟩)
  | .ca996 => interpretationOf library physicalAssetBasisCode physicalAssetBasisPlan
      .physicalAssetBasis .physicalAssetBasis physicalAssetBasis_every_paragraph (.ca996 (true,true,false,true,20800,18000,4000))
  | .ca998 => interpretationOf library physicalAssetBasisCode physicalAssetBasisPlan
      .physicalAssetBasis .physicalAssetBasis physicalAssetBasis_every_paragraph (.ca998 (true,85000000,-1500000,none,false,83000000))
  | .ca1254 => interpretationOf library physicalAssetBasisCode physicalAssetBasisPlan
      .physicalAssetBasis .physicalAssetBasis physicalAssetBasis_every_paragraph (.ca1254 (true,false))
  | .ca1365 => interpretationOf library physicalAssetBasisCode physicalAssetBasisPlan
      .physicalAssetBasis .physicalAssetBasis physicalAssetBasis_every_paragraph (.ca1365 (false,false,true,false,false,true))
  | .ca401x10 => interpretationOf library physicalAssetBasisCode physicalAssetBasisPlan
      .physicalAssetBasis .physicalAssetBasis physicalAssetBasis_every_paragraph (.ca401x10 pipelineExample)
  | .ca1152v20193332 => interpretationOf library allocatedAircraftCode allocatedAircraftPlan
      .allocatedAircraft .allocatedAircraft allocatedAircraft_every_paragraph (.ca1152v20193332 earlierCarrier)
  | .ca1152v20193333 => interpretationOf library allocatedAircraftCode allocatedAircraftPlan
      .allocatedAircraft .allocatedAircraft allocatedAircraft_every_paragraph (.ca1152v20193333 routeExample)
  | .ca1154 => interpretationOf library allocatedAircraftCode allocatedAircraftPlan
      .allocatedAircraft .allocatedAircraft allocatedAircraft_every_paragraph (.ca1154 routeExample)
  | .ca1155 => interpretationOf library allocatedAircraftCode allocatedAircraftPlan
      .allocatedAircraft .allocatedAircraft allocatedAircraft_every_paragraph (.ca1155 routeExample)
  | .ca1157 => interpretationOf library allocatedAircraftCode allocatedAircraftPlan
      .allocatedAircraft .allocatedAircraft allocatedAircraft_every_paragraph (.ca1157 routeExample)
  | .ca1153x5 => interpretationOf library allocatedAircraftCode allocatedAircraftPlan
      .allocatedAircraft .allocatedAircraft allocatedAircraft_every_paragraph (.ca1153x5 ⟨2026,true,some ⟨2026,2,10⟩,2020,false,true,4,3,true,false⟩)
  | .ca1160 => interpretationOf library allocatedAircraftCode allocatedAircraftPlan
      .allocatedAircraft .allocatedAircraft allocatedAircraft_every_paragraph (.ca1160 managedFleet)
  | .ca1161 => interpretationOf library allocatedAircraftCode allocatedAircraftPlan
      .allocatedAircraft .allocatedAircraft allocatedAircraft_every_paragraph (.ca1161 managedFleet)
  | .ca1162 => interpretationOf library allocatedAircraftCode allocatedAircraftPlan
      .allocatedAircraft .allocatedAircraft allocatedAircraft_every_paragraph (.ca1162 managedFleet)
  | .ca401x15 => interpretationOf library pastAircraftMarketsCode pastAircraftMarketsPlan
      .pastAircraftMarkets .pastAircraftMarkets pastAircraftMarkets_every_paragraph (.ca401x15 olderIllustration)
  | .ca401x17 => interpretationOf library pastAircraftMarketsCode pastAircraftMarketsPlan
      .pastAircraftMarkets .pastAircraftMarkets pastAircraftMarkets_every_paragraph (.ca401x17 passengerSeries)
  | .ca408 => interpretationOf library assessorDisclosureCode assessorDisclosurePlan
      .assessorDisclosure .assessorDisclosure assessorDisclosure_every_paragraph (.ca408 requestedAssessment)
  | .ca409 => interpretationOf library assessorDisclosureCode assessorDisclosurePlan
      .assessorDisclosure .assessorDisclosure assessorDisclosure_every_paragraph (.ca409 requestedAssessment)
  | .ca408x2 => interpretationOf library assessorDisclosureCode assessorDisclosurePlan
      .assessorDisclosure .assessorDisclosure assessorDisclosure_every_paragraph (.ca408x2 {requestedAssessment with comparableSaleUsed := true})
  | .ca408x3 => interpretationOf library assessorDisclosureCode assessorDisclosurePlan
      .assessorDisclosure .assessorDisclosure assessorDisclosure_every_paragraph (.ca408x3 {requestedAssessment with recordKind := .characteristic})
  | .ca408x4 => interpretationOf library assessorDisclosureCode assessorDisclosurePlan
      .assessorDisclosure .assessorDisclosure assessorDisclosure_every_paragraph (.ca408x4 {requestedAssessment with requester := .cityFinanceDesignee, purpose := .documentary11901, needCertified := true, perjuryAndConfidentialityCertified := true})
  | .ca408x1 => interpretationOf library assessorDisclosureCode assessorDisclosurePlan
      .assessorDisclosure .assessorDisclosure assessorDisclosure_every_paragraph (.ca408x1 ⟨50000,true,⟨2025,4,30⟩,⟨2024,9,8⟩,some ⟨2024,9,9⟩,false,true,true,true,false,true,1950⟩)
  | .ca441 => interpretationOf library localAnnualStatementsCode localAnnualStatementsPlan
      .localAnnualStatements .localAnnualStatements localAnnualStatements_every_paragraph (.ca441 delayedPostmark)
  | .ca463 => interpretationOf library localAnnualStatementsCode localAnnualStatementsPlan
      .localAnnualStatements .localAnnualStatements localAnnualStatements_every_paragraph (.ca463 {delayedPostmark with channel := .office})
  | .ca441x5 => interpretationOf library localAnnualStatementsCode localAnnualStatementsPlan
      .localAnnualStatements .localAnnualStatements localAnnualStatements_every_paragraph (.ca441x5 ⟨true,true,true,.office,false,false⟩)
  | .ca442 => interpretationOf library localAnnualStatementsCode localAnnualStatementsPlan
      .localAnnualStatements .localAnnualStatements localAnnualStatements_every_paragraph (.ca442 ⟨true,true,true,true,true,true,true,"Kern","Kern","Bakersfield"⟩)
  | .ca443 => interpretationOf library localAnnualStatementsCode localAnnualStatementsPlan
      .localAnnualStatements .localAnnualStatements localAnnualStatements_every_paragraph (.ca443 ⟨true,true,true,true,true,true,true,"Kern","Kern","Bakersfield"⟩)
  | .ca452 => interpretationOf library localAnnualStatementsCode localAnnualStatementsPlan
      .localAnnualStatements .localAnnualStatements localAnnualStatements_every_paragraph (.ca452 2025)
  | .ca454 => interpretationOf library localAnnualStatementsCode localAnnualStatementsPlan
      .localAnnualStatements .localAnnualStatements localAnnualStatements_every_paragraph (.ca454 localFactory)
  | .ca462 => interpretationOf library localAnnualStatementsCode localAnnualStatementsPlan
      .localAnnualStatements .localAnnualStatements localAnnualStatements_every_paragraph (.ca462 localFactory)
  | .ca470 => interpretationOf library localAnnualStatementsCode localAnnualStatementsPlan
      .localAnnualStatements .localAnnualStatements localAnnualStatements_every_paragraph (.ca470 localFactory)
  | .ca465 => interpretationOf library localAnnualStatementsCode localAnnualStatementsPlan
      .localAnnualStatements .localAnnualStatements localAnnualStatements_every_paragraph (.ca465 ⟨⟨2015,1,1⟩,true,some ⟨2020,1,1⟩,true,⟨2025,3,2⟩⟩)
  | .ca467 => interpretationOf library localAnnualStatementsCode localAnnualStatementsPlan
      .localAnnualStatements .localAnnualStatements localAnnualStatements_every_paragraph (.ca467 (2025,some ⟨2024,4,2⟩,true,true))
  | .ca469 => interpretationOf library countyAuditSelectionCode countyAuditSelectionPlan
      .countyAuditSelection .countyAuditSelection countyAuditSelection_every_paragraph (.ca469 tradedFixtures)
  | .ca480 => interpretationOf library recordingTransfersCode recordingTransfersPlan
      .recordingTransfers .recordingTransfers recordingTransfers_every_paragraph (.ca480 deedNotice)
  | .ca480x3 => interpretationOf library recordingTransfersCode recordingTransfersPlan
      .recordingTransfers .recordingTransfers recordingTransfers_every_paragraph (.ca480x3 deedNotice)
  | .ca480x4 => interpretationOf library recordingTransfersCode recordingTransfersPlan
      .recordingTransfers .recordingTransfers recordingTransfers_every_paragraph (.ca480x4 deedNotice)
  | .ca480x1 => interpretationOf library recordingTransfersCode recordingTransfersPlan
      .recordingTransfers .recordingTransfers recordingTransfers_every_paragraph (.ca480x1 (transferredShares true))
  | .ca480x2 => interpretationOf library recordingTransfersCode recordingTransfersPlan
      .recordingTransfers .recordingTransfers recordingTransfers_every_paragraph (.ca480x2 (transferredShares false))
  | .ca480x5 => interpretationOf library recordingTransfersCode recordingTransfersPlan
      .recordingTransfers .recordingTransfers recordingTransfers_every_paragraph (.ca480x5 ⟨⟨true,true,true,⟨2025,1,5⟩,true,true,true,⟨2025,1,1⟩⟩,false,true,true,true,true,true,true,true,true,false,false,false,false⟩)
  | .ca480x6 => interpretationOf library recordingTransfersCode recordingTransfersPlan
      .recordingTransfers .recordingTransfers recordingTransfers_every_paragraph (.ca480x6 ⟨⟨true,true,true,⟨2025,1,5⟩,true,true,true,⟨2025,1,1⟩⟩,false,true,true,true,true,true,true,true,true,false,false,false,false⟩)
  | .ca480x7 => interpretationOf library recordingTransfersCode recordingTransfersPlan
      .recordingTransfers .recordingTransfers recordingTransfers_every_paragraph (.ca480x7 ⟨⟨⟨2025,1,15⟩,true,.officer,true,some 46⟩,true,true,true,true,true,true,⟨2025,6,1⟩⟩)
  | .ca480x8 => interpretationOf library recordingTransfersCode recordingTransfersPlan
      .recordingTransfers .recordingTransfers recordingTransfers_every_paragraph (.ca480x8 ⟨true,true,some ⟨2025,1,22⟩,2025,false,false,false,false,none,⟨2025,6,1⟩,[buyerCharge]⟩)
  | .ca482 => interpretationOf library recordingTransfersCode recordingTransfersPlan
      .recordingTransfers .recordingTransfers recordingTransfers_every_paragraph (.ca482 buyerCharge)
  | .ca483 => interpretationOf library recordingTransfersCode recordingTransfersPlan
      .recordingTransfers .recordingTransfers recordingTransfers_every_paragraph (.ca483 (⟨⟨2025,8,1⟩,none,none,some ⟨2025,9,30⟩,true,false,false,true⟩,false))
  | .ca531 => interpretationOf library localEscapedPropertyCode localEscapedPropertyPlan
      .localEscapedProperty .localEscapedProperty localEscapedProperty_every_paragraph (.ca531 lostHomeBenefit)
  | .ca531x6 => interpretationOf library localEscapedPropertyCode localEscapedPropertyPlan
      .localEscapedProperty .localEscapedProperty localEscapedProperty_every_paragraph (.ca531x6 lostHomeBenefit)
  | .ca531x2 => interpretationOf library localEscapedPropertyCode localEscapedPropertyPlan
      .localEscapedProperty .localEscapedProperty localEscapedProperty_every_paragraph (.ca531x2 interveningSale)
  | .ca531x7 => interpretationOf library localEscapedPropertyCode localEscapedPropertyPlan
      .localEscapedProperty .localEscapedProperty localEscapedProperty_every_paragraph (.ca531x7 ⟨true,true,false,true,false,0,false,false,0⟩)
  | .ca532x2 => interpretationOf library localEscapedPropertyCode localEscapedPropertyPlan
      .localEscapedProperty .localEscapedProperty localEscapedProperty_every_paragraph (.ca532x2 ⟨false,false,false,false,false,7000000,false,true,1400000⟩)
  | .ca568 => interpretationOf library localEscapedPropertyCode localEscapedPropertyPlan
      .localEscapedProperty .localEscapedProperty localEscapedProperty_every_paragraph (.ca568 ⟨false,true,false,false,false,0,false,false,0⟩)
  | .ca531x8 => interpretationOf library localEscapedPropertyCode localEscapedPropertyPlan
      .localEscapedProperty .localEscapedProperty localEscapedProperty_every_paragraph (.ca531x8 assessedOmission)
  | .ca532 => interpretationOf library localEscapedPropertyCode localEscapedPropertyPlan
      .localEscapedProperty .localEscapedProperty localEscapedProperty_every_paragraph (.ca532 assessedOmission)
  | .ca532x1 => interpretationOf library localEscapedPropertyCode localEscapedPropertyPlan
      .localEscapedProperty .localEscapedProperty localEscapedProperty_every_paragraph (.ca532x1 assessedOmission)
  | .ca534 => interpretationOf library localEscapedPropertyCode localEscapedPropertyPlan
      .localEscapedProperty .localEscapedProperty localEscapedProperty_every_paragraph (.ca534 assessedOmission)
  | .ca536 => interpretationOf library localEscapedPropertyCode localEscapedPropertyPlan
      .localEscapedProperty .localEscapedProperty localEscapedProperty_every_paragraph (.ca536 (340000,90000))
  | .ca538 => interpretationOf library localEscapedPropertyCode localEscapedPropertyPlan
      .localEscapedProperty .localEscapedProperty localEscapedProperty_every_paragraph (.ca538 ⟨false,true,5,some ⟨2025,3,3⟩,some ⟨2025,4,5⟩⟩)

def catalog : List Code := [
  .ca1622x1, .ca1622x2, .ca1623, .ca1624, .ca1624x1,
  .ca1624x05, .ca1624x01, .ca1624x02, .ca1612x7, .ca1622x6,
  .ca1750, .ca1752, .ca1753x1, .ca1754, .ca1755x1,
  .ca1637, .ca1640x1, .ca1641x1, .ca1641x5, .ca1642,
  .ca1643, .ca1645, .ca1646, .ca1817, .ca1840,
  .ca2131, .ca2132, .ca2133, .ca670, .ca671,
  .ca672, .ca674, .ca675, .ca676, .ca1717x1,
  .ca681, .ca721x5, .ca722x5, .ca733, .ca744,
  .ca759, .ca755, .ca756, .ca760, .ca826,
  .ca830, .ca830x1, .ca833, .ca863, .ca864,
  .ca867, .ca988, .ca995, .ca995x2, .ca997,
  .ca994, .ca996, .ca998, .ca1254, .ca1365,
  .ca401x10, .ca1152v20193332, .ca1152v20193333, .ca1154, .ca1155,
  .ca1157, .ca1153x5, .ca1160, .ca1161, .ca1162,
  .ca401x15, .ca401x17, .ca408, .ca409, .ca408x2,
  .ca408x3, .ca408x4, .ca408x1, .ca441, .ca463,
  .ca441x5, .ca442, .ca443, .ca452, .ca454,
  .ca462, .ca470, .ca465, .ca467, .ca469,
  .ca480, .ca480x3, .ca480x4, .ca480x1, .ca480x2,
  .ca480x5, .ca480x6, .ca480x7, .ca480x8, .ca482,
  .ca483, .ca531, .ca531x6, .ca531x2, .ca531x7,
  .ca532x2, .ca568, .ca531x8, .ca532, .ca532x1,
  .ca534, .ca536, .ca538]
end TaxLaw.StateProcedureStaffingAppealsLaw
