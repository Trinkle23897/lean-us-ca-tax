import TaxLaw.IncomeDeductionsEstateInterestRules
namespace TaxLaw.IncomeDeductionsEstateInterestLaw
open Lean
open TaxLaw.IncomeDeductionsLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def estateInterestCode : PropertyDeathTest → Code
  | .include2033 .. => .include2033
  | .include2034 .. => .include2034
  | .include2035 .. => .include2035
  | .include2036 .. => .include2036
  | .include2037 .. => .include2037
  | .include2038 .. => .include2038
  | .include2039 .. => .include2039
  | .include2040 .. => .include2040
  | .include2041 .. => .include2041
  | .include2042 .. => .include2042
  | .include2043 .. => .include2043
  | .include2044 .. => .include2044
  | .include2045 .. => .include2045
  | .include2046 .. => .include2046
  | .include2514 .. => .include2514
  | .include2516 .. => .include2516
  | .include2518 .. => .include2518
  | .include2519 .. => .include2519

theorem estateInterest_every_paragraph (x : PropertyDeathTest) :
    coveredRows (propertyDeathPlan x) (estateInterestCode x).words ∧
    consequence ⟨estateInterestCode x,some true,.estateInterest x⟩ = .effect (.estateInterest (decidePlan (propertyDeathPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def propertyElectionCode : DeathValuationChoice → Code
  | .land2031 .. => .land2031
  | .period2032 .. => .period2032

theorem propertyElection_every_paragraph (x : DeathValuationChoice) :
    coveredRows (deathElectionValues x) (propertyElectionCode x).words ∧
    consequence ⟨propertyElectionCode x,some true,.propertyElection x⟩ = .effect (.propertyElection (decidePlan (deathElectionValues x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def qualifiedUseCode : QualifiedLand → Code
  | .ruralEstate .. => .ruralEstate

theorem qualifiedUse_every_paragraph (x : QualifiedLand) :
    coveredRows (qualifiedLandPlan x) (qualifiedUseCode x).words ∧
    consequence ⟨qualifiedUseCode x,some true,.qualifiedUse x⟩ = .effect (.qualifiedUse (decidePlan (qualifiedLandPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def localProceedingCode : LocalProceeding → Code
  | .escapeBalance .. => .escapeBalance
  | .witnessCounty .. => .witnessCounty
  | .alternates .. => .alternates
  | .challengeMember .. => .challengeMember
  | .countiesAppeal .. => .countiesAppeal
  | .fileAfterNotice .. => .fileAfterNotice
  | .retainPosting .. => .retainPosting
  | .collectJune .. => .collectJune
  | .publishDistrict .. => .publishDistrict
  | .costJudge .. => .costJudge
  | .retainCertificate .. => .retainCertificate
  | .licenseRenewal .. => .licenseRenewal

theorem localProceeding_every_paragraph (x : LocalProceeding) :
    coveredRows (countyHearingPlan x) (localProceedingCode x).words ∧
    consequence ⟨localProceedingCode x,some true,.localProceeding x⟩ = .effect (.localProceeding (decidePlan (countyHearingPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def agencyAssessmentCode : SurchargeProceeding → Code
  | .cigaretteEffect .. => .cigaretteEffect
  | .billingStart .. => .billingStart
  | .utilityDeposit .. => .utilityDeposit
  | .telephoneSplit .. => .telephoneSplit
  | .serviceSurcharges .. => .serviceSurcharges
  | .serviceSecurity .. => .serviceSecurity
  | .refusalCount .. => .refusalCount
  | .lithiumCommittee .. => .lithiumCommittee
  | .motorAssessment .. => .motorAssessment
  | .dieselSection6 .. => .dieselSection6
  | .dieselSection7 .. => .dieselSection7
  | .accountRecovery .. => .accountRecovery

theorem agencyAssessment_every_paragraph (x : SurchargeProceeding) :
    coveredRows (agencyAssessmentPlan x) (agencyAssessmentCode x).words ∧
    consequence ⟨agencyAssessmentCode x,some true,.agencyAssessment x⟩ = .effect (.agencyAssessment (decidePlan (agencyAssessmentPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def exemptReportCode : AnnualAuthority → Code
  | .exemptAnnual .. => .exemptAnnual
  | .exemptState .. => .exemptState
  | .authority23771 .. => .authority23771
  | .authority23774 .. => .authority23774
  | .authority23775 .. => .authority23775
  | .authority23776 .. => .authority23776
  | .authority23777 .. => .authority23777
  | .authority23778 .. => .authority23778

theorem exemptReport_every_paragraph (x : AnnualAuthority) :
    coveredRows (exemptReportingPlan x) (exemptReportCode x).words ∧
    consequence ⟨exemptReportCode x,some true,.exemptReport x⟩ = .effect (.exemptReport (decidePlan (exemptReportingPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def refundLimitCode : RefundPeriods → Code
  | .error .. => .error
  | .period .. => .period
  | .interest .. => .interest
  | .suit .. => .suit

theorem refundLimit_every_paragraph (x : RefundPeriods) :
    coveredRows (refundPeriodPlan x) (refundLimitCode x).words ∧
    consequence ⟨refundLimitCode x,some true,.refundLimit x⟩ = .effect (.refundLimit (decidePlan (refundPeriodPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def stateTaxFrameCode : PersonalFrame → Code
  | .ventureFrame .. => .ventureFrame
  | .pubFrame .. => .pubFrame
  | .personalPeriod .. => .personalPeriod
  | .residentLeg .. => .residentLeg
  | .partYearStatus .. => .partYearStatus
  | .labor .. => .labor
  | .convention .. => .convention
  | .insuredParty .. => .insuredParty
  | .rdpTreatment .. => .rdpTreatment
  | .stateIncorporation .. => .stateIncorporation
  | .preReform .. => .preReform
  | .timingAct .. => .timingAct
  | .relatedSources .. => .relatedSources
  | .priceSeries .. => .priceSeries

theorem stateTaxFrame_every_paragraph (x : PersonalFrame) :
    coveredRows (personalFrameRows x) (stateTaxFrameCode x).words ∧
    consequence ⟨stateTaxFrameCode x,some true,.stateTaxFrame x⟩ = .effect (.stateTaxFrame (decidePlan (personalFrameRows x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def trustBranchesCode : FiduciaryDisposition → Code
  | .sec17731 .. => .sec17731
  | .sec17731_5 .. => .sec17731_5
  | .sec17733 .. => .sec17733
  | .sec17736 .. => .sec17736
  | .sec17737 .. => .sec17737
  | .sec17742 .. => .sec17742
  | .sec17745 .. => .sec17745
  | .sec17751 .. => .sec17751
  | .sec17752 .. => .sec17752
  | .sec17760_5 .. => .sec17760_5
  | .secUS_644 .. => .secUS_644
  | .secUS_645 .. => .secUS_645
  | .secUS_663 .. => .secUS_663
  | .secUS_681 .. => .secUS_681
  | .secUS_683 .. => .secUS_683
  | .secUS_684 .. => .secUS_684
  | .secUS_685 .. => .secUS_685
  | .secUS_692 .. => .secUS_692

theorem trustBranches_every_paragraph (x : FiduciaryDisposition) :
    coveredRows (fiduciarySection x) (trustBranchesCode x).words ∧
    consequence ⟨trustBranchesCode x,some true,.trustBranches x⟩ = .effect (.trustBranches (decidePlan (fiduciarySection x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def sourceAndShareCode : OwnerMovingStates → Code
  | .sec17855 .. => .sec17855
  | .sec17859 .. => .sec17859
  | .secUS_708 .. => .secUS_708
  | .sec17951 .. => .sec17951
  | .sec17952_5 .. => .sec17952_5
  | .sec17955 .. => .sec17955
  | .sec18001 .. => .sec18001
  | .sec18002 .. => .sec18002
  | .sec18004 .. => .sec18004
  | .sec18005 .. => .sec18005
  | .sec18006 .. => .sec18006

theorem sourceAndShare_every_paragraph (x : OwnerMovingStates) :
    coveredRows (stateOwnerDecision x) (sourceAndShareCode x).words ∧
    consequence ⟨sourceAndShareCode x,some true,.sourceAndShare x⟩ = .effect (.sourceAndShare (decidePlan (stateOwnerDecision x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def localEntitiesCode : OperatingTaxFacts → Code
  | .sec17935 .. => .sec17935
  | .sec17937 .. => .sec17937
  | .sec17941 .. => .sec17941
  | .sec17942 .. => .sec17942
  | .sec17944 .. => .sec17944
  | .sec17947 .. => .sec17947
  | .sec17948 .. => .sec17948
  | .sec17948_3 .. => .sec17948_3

theorem localEntities_every_paragraph (x : OperatingTaxFacts) :
    coveredRows (operatingTaxesOnRegister x) (localEntitiesCode x).words ∧
    consequence ⟨localEntitiesCode x,some true,.localEntities x⟩ = .effect (.localEntities (decidePlan (operatingTaxesOnRegister x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .include2033 => interpretationOf library estateInterestCode propertyDeathPlan
      .estateInterest .estateInterest estateInterest_every_paragraph (.include2033 (14500000))
  | .include2034 => interpretationOf library estateInterestCode propertyDeathPlan
      .estateInterest .estateInterest estateInterest_every_paragraph (.include2034 ((true,800000)))
  | .include2035 => interpretationOf library estateInterestCode propertyDeathPlan
      .estateInterest .estateInterest estateInterest_every_paragraph (.include2035 (beforePower))
  | .include2036 => interpretationOf library estateInterestCode propertyDeathPlan
      .estateInterest .estateInterest estateInterest_every_paragraph (.include2036 (voteInterest 2000))
  | .include2037 => interpretationOf library estateInterestCode propertyDeathPlan
      .estateInterest .estateInterest estateInterest_every_paragraph (.include2037 (bothRights))
  | .include2038 => interpretationOf library estateInterestCode propertyDeathPlan
      .estateInterest .estateInterest estateInterest_every_paragraph (.include2038 (bothRights))
  | .include2039 => interpretationOf library estateInterestCode propertyDeathPlan
      .estateInterest .estateInterest estateInterest_every_paragraph (.include2039 (⟨true,true,false,true,300000,100000,25000,420000⟩))
  | .include2040 => interpretationOf library estateInterestCode propertyDeathPlan
      .estateInterest .estateInterest estateInterest_every_paragraph (.include2040 ((⟨true,true,true,.contributions 1400000 500000,3000000⟩,false)))
  | .include2041 => interpretationOf library estateInterestCode propertyDeathPlan
      .estateInterest .estateInterest estateInterest_every_paragraph (.include2041 (jointLapse))
  | .include2042 => interpretationOf library estateInterestCode propertyDeathPlan
      .estateInterest .estateInterest estateInterest_every_paragraph (.include2042 (⟨true,53000,2900000,false,5001,100000,false⟩))
  | .include2043 => interpretationOf library estateInterestCode propertyDeathPlan
      .estateInterest .estateInterest estateInterest_every_paragraph (.include2043 (⟨2036,3000000,640000,240000,rightsUnderAgreement⟩))
  | .include2044 => interpretationOf library estateInterestCode propertyDeathPlan
      .estateInterest .estateInterest estateInterest_every_paragraph (.include2044 (survivingSpouseQtip))
  | .include2045 => interpretationOf library estateInterestCode propertyDeathPlan
      .estateInterest .estateInterest estateInterest_every_paragraph (.include2045 ((2036,some true)))
  | .include2046 => interpretationOf library estateInterestCode propertyDeathPlan
      .estateInterest .estateInterest estateInterest_every_paragraph (.include2046 (nineMonthsClaim))
  | .include2514 => interpretationOf library estateInterestCode propertyDeathPlan
      .estateInterest .estateInterest estateInterest_every_paragraph (.include2514 (jointLapse))
  | .include2516 => interpretationOf library estateInterestCode propertyDeathPlan
      .estateInterest .estateInterest estateInterest_every_paragraph (.include2516 (rightsUnderAgreement))
  | .include2518 => interpretationOf library estateInterestCode propertyDeathPlan
      .estateInterest .estateInterest estateInterest_every_paragraph (.include2518 (nineMonthsClaim))
  | .include2519 => interpretationOf library estateInterestCode propertyDeathPlan
      .estateInterest .estateInterest estateInterest_every_paragraph (.include2519 ({survivingSpouseQtip with coveredDisposition2519 := true}))
  | .land2031 => interpretationOf library propertyElectionCode deathElectionValues
      .propertyElection .propertyElection propertyElection_every_paragraph (.land2031 (landSample 299999))
  | .period2032 => interpretationOf library propertyElectionCode deathElectionValues
      .propertyElection .propertyElection propertyElection_every_paragraph (.period2032 (marketAtSix false))
  | .ruralEstate => interpretationOf library qualifiedUseCode qualifiedLandPlan
      .qualifiedUse .qualifiedUse qualifiedUse_every_paragraph (.ruralEstate (⟨halfReplaced,false,false⟩))
  | .escapeBalance => interpretationOf library localProceedingCode countyHearingPlan
      .localProceeding .localProceeding localProceeding_every_paragraph (.escapeBalance (⟨true,[⟨true,true,true,true,500000⟩,⟨true,false,true,true,180000⟩],[100000,50000],20000⟩))
  | .witnessCounty => interpretationOf library localProceedingCode countyHearingPlan
      .localProceeding .localProceeding localProceeding_every_paragraph (.witnessCounty (twoDayAppearance))
  | .alternates => interpretationOf library localProceedingCode countyHearingPlan
      .localProceeding .localProceeding localProceeding_every_paragraph (.alternates (⟨2,true,false,true⟩))
  | .challengeMember => interpretationOf library localProceedingCode countyHearingPlan
      .localProceeding .localProceeding localProceeding_every_paragraph (.challengeMember (⟨true,true,⟨2025,8,1⟩,some ⟨2025,8,3⟩,some ⟨2025,8,13⟩,true,false⟩))
  | .countiesAppeal => interpretationOf library localProceedingCode countyHearingPlan
      .localProceeding .localProceeding localProceeding_every_paragraph (.countiesAppeal (⟨[7,9,9],true,9⟩))
  | .fileAfterNotice => interpretationOf library localProceedingCode countyHearingPlan
      .localProceeding .localProceeding localProceeding_every_paragraph (.fileAfterNotice (postedCopy))
  | .retainPosting => interpretationOf library localProceedingCode countyHearingPlan
      .localProceeding .localProceeding localProceeding_every_paragraph (.retainPosting ({postedCopy with asOf := ⟨2025,6,2⟩}))
  | .collectJune => interpretationOf library localProceedingCode countyHearingPlan
      .localProceeding .localProceeding localProceeding_every_paragraph (.collectJune (taxOfficeClosing))
  | .publishDistrict => interpretationOf library localProceedingCode countyHearingPlan
      .localProceeding .localProceeding localProceeding_every_paragraph (.publishDistrict (⟨true,9999,10000⟩))
  | .costJudge => interpretationOf library localProceedingCode countyHearingPlan
      .localProceeding .localProceeding localProceeding_every_paragraph (.costJudge (⟨true,10000,10000⟩))
  | .retainCertificate => interpretationOf library localProceedingCode countyHearingPlan
      .localProceeding .localProceeding localProceeding_every_paragraph (.retainCertificate (⟨⟨2015,1,30⟩,⟨2025,2,4⟩,true,true,⟨2027,1,30⟩⟩))
  | .licenseRenewal => interpretationOf library localProceedingCode countyHearingPlan
      .localProceeding .localProceeding localProceeding_every_paragraph (.licenseRenewal (⟨true,⟨2024,12,10⟩,.renewed ⟨2025,1,1⟩⟩))
  | .cigaretteEffect => interpretationOf library agencyAssessmentCode agencyAssessmentPlan
      .agencyAssessment .agencyAssessment agencyAssessment_every_paragraph (.cigaretteEffect (⟨1989,1,1⟩))
  | .billingStart => interpretationOf library agencyAssessmentCode agencyAssessmentPlan
      .agencyAssessment .agencyAssessment agencyAssessment_every_paragraph (.billingStart (⟨1983,6,30⟩))
  | .utilityDeposit => interpretationOf library agencyAssessmentCode agencyAssessmentPlan
      .agencyAssessment .agencyAssessment agencyAssessment_every_paragraph (.utilityDeposit (electricSecurity))
  | .telephoneSplit => interpretationOf library agencyAssessmentCode agencyAssessmentPlan
      .agencyAssessment .agencyAssessment agencyAssessment_every_paragraph (.telephoneSplit (⟨2023,1,1⟩))
  | .serviceSurcharges => interpretationOf library agencyAssessmentCode agencyAssessmentPlan
      .agencyAssessment .agencyAssessment agencyAssessment_every_paragraph (.serviceSurcharges (emergencyBill))
  | .serviceSecurity => interpretationOf library agencyAssessmentCode agencyAssessmentPlan
      .agencyAssessment .agencyAssessment agencyAssessment_every_paragraph (.serviceSecurity ({electricSecurity with monthly := true, consecutiveCompliantMonths := 36}))
  | .refusalCount => interpretationOf library agencyAssessmentCode agencyAssessmentPlan
      .agencyAssessment .agencyAssessment agencyAssessment_every_paragraph (.refusalCount (⟨3,130000,24000⟩))
  | .lithiumCommittee => interpretationOf library agencyAssessmentCode agencyAssessmentPlan
      .agencyAssessment .agencyAssessment agencyAssessment_every_paragraph (.lithiumCommittee (oversightMembers))
  | .motorAssessment => interpretationOf library agencyAssessmentCode agencyAssessmentPlan
      .agencyAssessment .agencyAssessment agencyAssessment_every_paragraph (.motorAssessment (oneFuelPenalty 8405))
  | .dieselSection6 => interpretationOf library agencyAssessmentCode agencyAssessmentPlan
      .agencyAssessment .agencyAssessment agencyAssessment_every_paragraph (.dieselSection6 (oneFuelPenalty 60706))
  | .dieselSection7 => interpretationOf library agencyAssessmentCode agencyAssessmentPlan
      .agencyAssessment .agencyAssessment agencyAssessment_every_paragraph (.dieselSection7 (oneFuelPenalty 60707))
  | .accountRecovery => interpretationOf library agencyAssessmentCode agencyAssessmentPlan
      .agencyAssessment .agencyAssessment agencyAssessment_every_paragraph (.accountRecovery (⟨⟨2025,10,1⟩,true,6200,12500,18,90,true⟩))
  | .exemptAnnual => interpretationOf library exemptReportCode exemptReportingPlan
      .exemptReport .exemptReport exemptReport_every_paragraph (.exemptAnnual (associationExample))
  | .exemptState => interpretationOf library exemptReportCode exemptReportingPlan
      .exemptReport .exemptReport exemptReport_every_paragraph (.exemptState (foundationExample))
  | .authority23771 => interpretationOf library exemptReportCode exemptReportingPlan
      .exemptReport .exemptReport exemptReport_every_paragraph (.authority23771 (stateRemedyExample))
  | .authority23774 => interpretationOf library exemptReportCode exemptReportingPlan
      .exemptReport .exemptReport exemptReport_every_paragraph (.authority23774 (stateRemedyExample))
  | .authority23775 => interpretationOf library exemptReportCode exemptReportingPlan
      .exemptReport .exemptReport exemptReport_every_paragraph (.authority23775 (stateRemedyExample))
  | .authority23776 => interpretationOf library exemptReportCode exemptReportingPlan
      .exemptReport .exemptReport exemptReport_every_paragraph (.authority23776 (stateRemedyExample))
  | .authority23777 => interpretationOf library exemptReportCode exemptReportingPlan
      .exemptReport .exemptReport exemptReport_every_paragraph (.authority23777 (stateRemedyExample))
  | .authority23778 => interpretationOf library exemptReportCode exemptReportingPlan
      .exemptReport .exemptReport exemptReport_every_paragraph (.authority23778 (stateRemedyExample))
  | .error => interpretationOf library refundLimitCode refundPeriodPlan
      .refundLimit .refundLimit refundLimit_every_paragraph (.error (wrongCheck true))
  | .period => interpretationOf library refundLimitCode refundPeriodPlan
      .refundLimit .refundLimit refundLimit_every_paragraph (.period (.thirdParty wrongfulLevy))
  | .interest => interpretationOf library refundLimitCode refundPeriodPlan
      .refundLimit .refundLimit refundLimit_every_paragraph (.interest (wrongCheck true))
  | .suit => interpretationOf library refundLimitCode refundPeriodPlan
      .refundLimit .refundLimit refundLimit_every_paragraph (.suit (wrongCheck true))
  | .ventureFrame => interpretationOf library stateTaxFrameCode personalFrameRows
      .stateTaxFrame .stateTaxFrame stateTaxFrame_every_paragraph (.ventureFrame (⟨true,true,.partnership,true,true,true,true⟩))
  | .pubFrame => interpretationOf library stateTaxFrameCode personalFrameRows
      .stateTaxFrame .stateTaxFrame stateTaxFrame_every_paragraph (.pubFrame (⟨2025,Conform.energyPartnership 899999 true⟩))
  | .personalPeriod => interpretationOf library stateTaxFrameCode personalFrameRows
      .stateTaxFrame .stateTaxFrame stateTaxFrame_every_paragraph (.personalPeriod ((true,true)))
  | .residentLeg => interpretationOf library stateTaxFrameCode personalFrameRows
      .stateTaxFrame .stateTaxFrame stateTaxFrame_every_paragraph (.residentLeg (Assess.secondPerson 20000000))
  | .partYearStatus => interpretationOf library stateTaxFrameCode personalFrameRows
      .stateTaxFrame .stateTaxFrame stateTaxFrame_every_paragraph (.partYearStatus (Assess.yearFacts Assess.moved))
  | .labor => interpretationOf library stateTaxFrameCode personalFrameRows
      .stateTaxFrame .stateTaxFrame stateTaxFrame_every_paragraph (.labor (DefinitionLaw.serves))
  | .convention => interpretationOf library stateTaxFrameCode personalFrameRows
      .stateTaxFrame .stateTaxFrame stateTaxFrame_every_paragraph (.convention (⟨true,true,true⟩))
  | .insuredParty => interpretationOf library stateTaxFrameCode personalFrameRows
      .stateTaxFrame .stateTaxFrame stateTaxFrame_every_paragraph (.insuredParty (.ordinaryOrEndowment (Conform.examplePolicy 215000 110001)))
  | .rdpTreatment => interpretationOf library stateTaxFrameCode personalFrameRows
      .stateTaxFrame .stateTaxFrame stateTaxFrame_every_paragraph (.rdpTreatment (⟨2025,true,false,true,true,.disqualifies401a⟩))
  | .stateIncorporation => interpretationOf library stateTaxFrameCode personalFrameRows
      .stateTaxFrame .stateTaxFrame stateTaxFrame_every_paragraph (.stateIncorporation (enteringCA false))
  | .preReform => interpretationOf library stateTaxFrameCode personalFrameRows
      .stateTaxFrame .stateTaxFrame stateTaxFrame_every_paragraph (.preReform (⟨true,900,some 3,1984,10000,-2000,1200⟩))
  | .timingAct => interpretationOf library stateTaxFrameCode personalFrameRows
      .stateTaxFrame .stateTaxFrame stateTaxFrame_every_paragraph (.timingAct (Conform.october true))
  | .relatedSources => interpretationOf library stateTaxFrameCode personalFrameRows
      .stateTaxFrame .stateTaxFrame stateTaxFrame_every_paragraph (.relatedSources (true))
  | .priceSeries => interpretationOf library stateTaxFrameCode personalFrameRows
      .stateTaxFrame .stateTaxFrame stateTaxFrame_every_paragraph (.priceSeries ((1984,false)))
  | .sec17731 => interpretationOf library trustBranchesCode fiduciarySection
      .trustBranches .trustBranches trustBranches_every_paragraph (.sec17731 (FiduciaryLaw.decedent))
  | .sec17731_5 => interpretationOf library trustBranchesCode fiduciarySection
      .trustBranches .trustBranches trustBranches_every_paragraph (.sec17731_5 ((600000,450000)))
  | .sec17733 => interpretationOf library trustBranchesCode fiduciarySection
      .trustBranches .trustBranches trustBranches_every_paragraph (.sec17733 (FiduciaryLaw.taxOfTrust 240000))
  | .sec17736 => interpretationOf library trustBranchesCode fiduciarySection
      .trustBranches .trustBranches trustBranches_every_paragraph (.sec17736 (datedReserve 30))
  | .sec17737 => interpretationOf library trustBranchesCode fiduciarySection
      .trustBranches .trustBranches trustBranches_every_paragraph (.sec17737 (FiduciaryLaw.trustDecree 2019))
  | .sec17742 => interpretationOf library trustBranchesCode fiduciarySection
      .trustBranches .trustBranches trustBranches_every_paragraph (.sec17742 (.equalInterests (FiduciaryLaw.ftbSeats false)))
  | .sec17745 => interpretationOf library trustBranchesCode fiduciarySection
      .trustBranches .trustBranches trustBranches_every_paragraph (.sec17745 (FiduciaryLaw.accumulated false))
  | .sec17751 => interpretationOf library trustBranchesCode fiduciarySection
      .trustBranches .trustBranches trustBranches_every_paragraph (.sec17751 (newEstateFile))
  | .sec17752 => interpretationOf library trustBranchesCode fiduciarySection
      .trustBranches .trustBranches trustBranches_every_paragraph (.sec17752 (designatedOn 65))
  | .sec17760_5 => interpretationOf library trustBranchesCode fiduciarySection
      .trustBranches .trustBranches trustBranches_every_paragraph (.sec17760_5 (twoFunerals))
  | .secUS_644 => interpretationOf library trustBranchesCode fiduciarySection
      .trustBranches .trustBranches trustBranches_every_paragraph (.secUS_644 (⟨true,false,false⟩))
  | .secUS_645 => interpretationOf library trustBranchesCode fiduciarySection
      .trustBranches .trustBranches trustBranches_every_paragraph (.secUS_645 (newEstateFile))
  | .secUS_663 => interpretationOf library trustBranchesCode fiduciarySection
      .trustBranches .trustBranches trustBranches_every_paragraph (.secUS_663 (designatedOn 65))
  | .secUS_681 => interpretationOf library trustBranchesCode fiduciarySection
      .trustBranches .trustBranches trustBranches_every_paragraph (.secUS_681 (datedReserve 30))
  | .secUS_683 => interpretationOf library trustBranchesCode fiduciarySection
      .trustBranches .trustBranches trustBranches_every_paragraph (.secUS_683 (⟨true,true,false,6600⟩))
  | .secUS_684 => interpretationOf library trustBranchesCode fiduciarySection
      .trustBranches .trustBranches trustBranches_every_paragraph (.secUS_684 (FiduciaryLaw.foreignGain true))
  | .secUS_685 => interpretationOf library trustBranchesCode fiduciarySection
      .trustBranches .trustBranches trustBranches_every_paragraph (.secUS_685 (twoFunerals))
  | .secUS_692 => interpretationOf library trustBranchesCode fiduciarySection
      .trustBranches .trustBranches trustBranches_every_paragraph (.secUS_692 (FiduciaryLaw.decedent))
  | .sec17855 => interpretationOf library sourceAndShareCode stateOwnerDecision
      .sourceAndShare .sourceAndShare sourceAndShare_every_paragraph (.sec17855 (⟨300,900,800,500⟩))
  | .sec17859 => interpretationOf library sourceAndShareCode stateOwnerDecision
      .sourceAndShare .sourceAndShare sourceAndShare_every_paragraph (.sec17859 ((2018,true)))
  | .secUS_708 => interpretationOf library sourceAndShareCode stateOwnerDecision
      .sourceAndShare .sourceAndShare sourceAndShare_every_paragraph (.secUS_708 (.merger ⟨5100,5100⟩ false none))
  | .sec17951 => interpretationOf library sourceAndShareCode stateOwnerDecision
      .sourceAndShare .sourceAndShare sourceAndShare_every_paragraph (.sec17951 (⟨true,10000,.motor14503⟩))
  | .sec17952_5 => interpretationOf library sourceAndShareCode stateOwnerDecision
      .sourceAndShare .sourceAndShare sourceAndShare_every_paragraph (.sec17952_5 (MembersLaw.retiredPartner 10))
  | .sec17955 => interpretationOf library sourceAndShareCode stateOwnerDecision
      .sourceAndShare .sourceAndShare sourceAndShare_every_paragraph (.sec17955 (MembersLaw.portfolio 45000 false))
  | .sec18001 => interpretationOf library sourceAndShareCode stateOwnerDecision
      .sourceAndShare .sourceAndShare sourceAndShare_every_paragraph (.sec18001 (creditFixture true))
  | .sec18002 => interpretationOf library sourceAndShareCode stateOwnerDecision
      .sourceAndShare .sourceAndShare sourceAndShare_every_paragraph (.sec18002 (creditFixture false))
  | .sec18004 => interpretationOf library sourceAndShareCode stateOwnerDecision
      .sourceAndShare .sourceAndShare sourceAndShare_every_paragraph (.sec18004 (trustTwoStates))
  | .sec18005 => interpretationOf library sourceAndShareCode stateOwnerDecision
      .sourceAndShare .sourceAndShare sourceAndShare_every_paragraph (.sec18005 (trustTwoStates))
  | .sec18006 => interpretationOf library sourceAndShareCode stateOwnerDecision
      .sourceAndShare .sourceAndShare sourceAndShare_every_paragraph (.sec18006 (⟨.sCorp false true,.netIncome,9800,2,5⟩))
  | .sec17935 => interpretationOf library localEntitiesCode operatingTaxesOnRegister
      .localEntities .localEntities localEntities_every_paragraph (.sec17935 (openingBusiness .lp 2027))
  | .sec17937 => interpretationOf library localEntitiesCode operatingTaxesOnRegister
      .localEntities .localEntities localEntities_every_paragraph (.sec17937 (MembersLaw.closingCase .lp 16))
  | .sec17941 => interpretationOf library localEntitiesCode operatingTaxesOnRegister
      .localEntities .localEntities localEntities_every_paragraph (.sec17941 (openingBusiness .llc 2027))
  | .sec17942 => interpretationOf library localEntitiesCode operatingTaxesOnRegister
      .localEntities .localEntities localEntities_every_paragraph (.sec17942 (llcIncomeYear 2027 250000 900))
  | .sec17944 => interpretationOf library localEntitiesCode operatingTaxesOnRegister
      .localEntities .localEntities localEntities_every_paragraph (.sec17944 (⟨⟨2026,4,10⟩,some ⟨2026,4,13⟩,true⟩))
  | .sec17947 => interpretationOf library localEntitiesCode operatingTaxesOnRegister
      .localEntities .localEntities localEntities_every_paragraph (.sec17947 (MembersLaw.closingCase .llc 16))
  | .sec17948 => interpretationOf library localEntitiesCode operatingTaxesOnRegister
      .localEntities .localEntities localEntities_every_paragraph (.sec17948 (openingBusiness .llp 2027))
  | .sec17948_3 => interpretationOf library localEntitiesCode operatingTaxesOnRegister
      .localEntities .localEntities localEntities_every_paragraph (.sec17948_3 (MembersLaw.closingCase .llp 16))

def catalog : List Code := [
  .include2033, .include2034, .include2035, .include2036, .include2037,
  .include2038, .include2039, .include2040, .include2041, .include2042,
  .include2043, .include2044, .include2045, .include2046, .include2514,
  .include2516, .include2518, .include2519, .land2031, .period2032,
  .ruralEstate, .escapeBalance, .witnessCounty, .alternates, .challengeMember,
  .countiesAppeal, .fileAfterNotice, .retainPosting, .collectJune, .publishDistrict,
  .costJudge, .retainCertificate, .licenseRenewal, .cigaretteEffect, .billingStart,
  .utilityDeposit, .telephoneSplit, .serviceSurcharges, .serviceSecurity, .refusalCount,
  .lithiumCommittee, .motorAssessment, .dieselSection6, .dieselSection7, .accountRecovery,
  .exemptAnnual, .exemptState, .authority23771, .authority23774, .authority23775,
  .authority23776, .authority23777, .authority23778, .error, .period,
  .interest, .suit, .ventureFrame, .pubFrame, .personalPeriod,
  .residentLeg, .partYearStatus, .labor, .convention, .insuredParty,
  .rdpTreatment, .stateIncorporation, .preReform, .timingAct, .relatedSources,
  .priceSeries, .sec17731, .sec17731_5, .sec17733, .sec17736,
  .sec17737, .sec17742, .sec17745, .sec17751, .sec17752,
  .sec17760_5, .secUS_644, .secUS_645, .secUS_663, .secUS_681,
  .secUS_683, .secUS_684, .secUS_685, .secUS_692, .sec17855,
  .sec17859, .secUS_708, .sec17951, .sec17952_5, .sec17955,
  .sec18001, .sec18002, .sec18004, .sec18005, .sec18006,
  .sec17935, .sec17937, .sec17941, .sec17942, .sec17944,
  .sec17947, .sec17948, .sec17948_3]
end TaxLaw.IncomeDeductionsEstateInterestLaw
