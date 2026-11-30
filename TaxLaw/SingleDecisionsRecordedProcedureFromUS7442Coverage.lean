import TaxLaw.SingleDecisionsRecordedProcedureFromUS7442Rules
namespace TaxLaw.SingleDecisionsRecordedProcedureFromUS7442Law
open Lean
open TaxLaw.SingleDecisionsLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def recordedProcedureFromUS7442Code : RecordedProcedureFromUS7442Question → Code
  | .grantJurisdictionUS7442 .. => .grantJurisdictionUS7442
  | .sitAtUS7445 .. => .sitAtUS7445
  | .evidenceRulesUS7453 .. => .evidenceRulesUS7453
  | .hearingNoticeUS7458 .. => .hearingNoticeUS7458
  | .publishedProofUS7462 .. => .publishedProofUS7462
  | .administrativeAuthorityUS7470 .. => .administrativeAuthorityUS7470
  | .spendingUS7472 .. => .spendingUS7472
  | .recordChargeUS7474 .. => .recordChargeUS7474
  | .changeSecretaryUS7484 .. => .changeSecretaryUS7484
  | .concessionCA19702 .. => .concessionCA19702
  | .omittedReturnCA19703 .. => .omittedReturnCA19703
  | .limitationCACA19704 .. => .limitationCACA19704
  | .staffUS8004 .. => .staffUS8004
  | .paidUS8005 .. => .paidUS8005
  | .exclusiveCoalUS9708 .. => .exclusiveCoalUS9708
  | .disregardUS9722 .. => .disregardUS9722
  | .committeeCA19546 .. => .committeeCA19546
  | .juriesCA19548_4 .. => .juriesCA19548_4
  | .governmentCostsCA19562 .. => .governmentCostsCA19562
  | .statisticsCA19563 .. => .statisticsCA19563
  | .otherCollectionsCA19566 .. => .otherCollectionsCA19566
  | .individualRecordsCA19570 .. => .individualRecordsCA19570
  | .eachFundUS6032 .. => .eachFundUS6032
  | .assignmentUS6038E .. => .assignmentUS6038E
  | .oilRecordsUS6117 .. => .oilRecordsUS6117
  | .othersUS6723 .. => .othersUS6723
  | .certificationCA19141 .. => .certificationCA19141

theorem recordedProcedureFromUS7442_every_paragraph (x : RecordedProcedureFromUS7442Question) :
    coveredRows (recordedProcedureFromUS7442Plan x) (recordedProcedureFromUS7442Code x).words ∧
    consequence ⟨recordedProcedureFromUS7442Code x,some true,.recordedProcedureFromUS7442 x⟩ = .effect (.recordedProcedureFromUS7442 (decidePlan (recordedProcedureFromUS7442Plan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def recordedInsuranceCode : RecordedInsuranceQuestion → Code
  | .priceComparisonsUS9819 .. => .priceComparisonsUS9819
  | .regulateUS9833 .. => .regulateUS9833
  | .taxesAssessedOrAssessableCA12005 .. => .taxesAssessedOrAssessableCA12005
  | .transitionalCA12202_1 .. => .transitionalCA12202_1
  | .managedOperativeCA12242 .. => .managedOperativeCA12242
  | .retaliatoryAssessCA12288 .. => .retaliatoryAssessCA12288
  | .businessEndCA12495 .. => .businessEndCA12495
  | .territorialJurisdictionCA12833 .. => .territorialJurisdictionCA12833
  | .suspensionProofCA12834 .. => .suspensionProofCA12834
  | .believedIllegalCA12952 .. => .believedIllegalCA12952
  | .antiInjunctionCA13101 .. => .antiInjunctionCA13101
  | .drawFundCA13152 .. => .drawFundCA13152
  | .nonadmittedNameCA13201 .. => .nonadmittedNameCA13201
  | .suspendedCA100_05 .. => .suspendedCA100_05
  | .residualBenefitCA97_361 .. => .residualBenefitCA97_361
  | .passthroughCA98_2 .. => .passthroughCA98_2
  | .earlierChangeCA99_2 .. => .earlierChangeCA99_2
  | .collectedCA61035 .. => .collectedCA61035

theorem recordedInsurance_every_paragraph (x : RecordedInsuranceQuestion) :
    coveredRows (recordedInsurancePlan x) (recordedInsuranceCode x).words ∧
    consequence ⟨recordedInsuranceCode x,some true,.recordedInsurance x⟩ = .effect (.recordedInsurance (decidePlan (recordedInsurancePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def recordedEstateCode : RecordedEstateQuestion → Code
  | .personalDebtCA13530 .. => .personalDebtCA13530
  | .remittanceCA13533 .. => .remittanceCA13533
  | .collectAsTaxCA13552 .. => .collectAsTaxCA13552
  | .copyBondCA13556 .. => .copyBondCA13556
  | .interstateSuitCA13683 .. => .interstateSuitCA13683
  | .uniformConstructionCA13810_2 .. => .uniformConstructionCA13810_2
  | .uniformCompromiseCA13810_3 .. => .uniformCompromiseCA13810_3
  | .uniformDomicileCA13820_11 .. => .uniformDomicileCA13820_11
  | .titleInterstateCA13820_12 .. => .titleInterstateCA13820_12
  | .federalEvidenceCA13830_7 .. => .federalEvidenceCA13830_7
  | .controllerCA14101 .. => .controllerCA14101
  | .employingCA14102 .. => .employingCA14102
  | .ruleMakingCA14103 .. => .ruleMakingCA14103
  | .requestedLawCA14104 .. => .requestedLawCA14104
  | .hearingsCA14201 .. => .hearingsCA14201
  | .titleLawCA16700 .. => .titleLawCA16700
  | .beneficiaryCA16753 .. => .beneficiaryCA16753
  | .officeCA16900 .. => .officeCA16900
  | .gstEmployeesCA16901 .. => .gstEmployeesCA16901
  | .gstRegulationCA16902 .. => .gstRegulationCA16902
  | .selfAppearCA16905 .. => .selfAppearCA16905
  | .clearedCA16950 .. => .clearedCA16950
  | .successorCA482_1 .. => .successorCA482_1
  | .inquiryCA484 .. => .inquiryCA484
  | .insurerEvidenceCA487 .. => .insurerEvidenceCA487
  | .giftCeilingUS2524 .. => .giftCeilingUS2524

theorem recordedEstate_every_paragraph (x : RecordedEstateQuestion) :
    coveredRows (recordedEstatePlan x) (recordedEstateCode x).words ∧
    consequence ⟨recordedEstateCode x,some true,.recordedEstate x⟩ = .effect (.recordedEstate (decidePlan (recordedEstatePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def recordedIncomeCode : RecordedIncomeQuestion → Code
  | .defaultCertificateCA23305d .. => .defaultCertificateCA23305d
  | .partsCA19501 .. => .partsCA19501
  | .officesCA19502 .. => .officesCA19502
  | .boardStaffCA19505 .. => .boardStaffCA19505
  | .temporaryCA19507 .. => .temporaryCA19507
  | .travelExpensesCA19508 .. => .travelExpensesCA19508
  | .faithfulStaffCA19509 .. => .faithfulStaffCA19509
  | .staffOathCA19511 .. => .staffOathCA19511
  | .claimsToEDDCA19519 .. => .claimsToEDDCA19519
  | .boardRewardCA19525 .. => .boardRewardCA19525
  | .retentionCA19530 .. => .retentionCA19530
  | .marriedLineCA19583 .. => .marriedLineCA19583
  | .mailedFormsCA19584 .. => .mailedFormsCA19584
  | .reimburseCA19592 .. => .reimburseCA19592
  | .transmitCA19601 .. => .transmitCA19601
  | .warrantsCA19603 .. => .warrantsCA19603
  | .independentCA19801 .. => .independentCA19801
  | .excludeCA23808 .. => .excludeCA23808
  | .barredOrgCA24357_5 .. => .barredOrgCA24357_5
  | .retainedLifeRuleCA17567 .. => .retainedLifeRuleCA17567
  | .livestockCA24661_5 .. => .livestockCA24661_5
  | .retainedForFirmCA24670 .. => .retainedForFirmCA24670
  | .compactCA25138 .. => .compactCA25138
  | .actNameCA25139 .. => .actNameCA25139
  | .publicBankCA23701aa .. => .publicBankCA23701aa
  | .instrumentalityIncomeCA23711_5 .. => .instrumentalityIncomeCA23711_5
  | .noFundingTaxCA17509 .. => .noFundingTaxCA17509
  | .outreach86CA189 .. => .outreach86CA189
  | .payeeCA19005 .. => .payeeCA19005
  | .consequencesCA19010 .. => .consequencesCA19010
  | .identifyMilitaryCA205_6 .. => .identifyMilitaryCA205_6
  | .oldVehicleCA17256 .. => .oldVehicleCA17256
  | .alaskaCA24355_3 .. => .alaskaCA24355_3
  | .rentToOwnCA24355_4 .. => .rentToOwnCA24355_4
  | .disasterCA17279_6 .. => .disasterCA17279_6
  | .no844CA18037_5 .. => .no844CA18037_5

theorem recordedIncome_every_paragraph (x : RecordedIncomeQuestion) :
    coveredRows (recordedIncomePlan x) (recordedIncomeCode x).words ∧
    consequence ⟨recordedIncomeCode x,some true,.recordedIncome x⟩ = .effect (.recordedIncome (decidePlan (recordedIncomePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def recordedIncomeFrom24905_5Code : RecordedIncomeFrom24905_5Question → Code
  | .caDealerMarkCA24905_5 .. => .caDealerMarkCA24905_5
  | .company844CA24950_5 .. => .company844CA24950_5
  | .noPublicLaw126CA24990_1 .. => .noPublicLaw126CA24990_1
  | .olderRevisionCA24344_7 .. => .olderRevisionCA24344_7
  | .educationCoordinationCA17201_7 .. => .educationCoordinationCA17201_7
  | .debtObligationCA24363 .. => .debtObligationCA24363
  | .surplusCA24406_6 .. => .surplusCA24406_6

theorem recordedIncomeFrom24905_5_every_paragraph (x : RecordedIncomeFrom24905_5Question) :
    coveredRows (recordedIncomeFrom24905_5Plan x) (recordedIncomeFrom24905_5Code x).words ∧
    consequence ⟨recordedIncomeFrom24905_5Code x,some true,.recordedIncomeFrom24905_5 x⟩ = .effect (.recordedIncomeFrom24905_5 (decidePlan (recordedIncomeFrom24905_5Plan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .grantJurisdictionUS7442 => interpretationOf library recordedProcedureFromUS7442Code recordedProcedureFromUS7442Plan
      .recordedProcedureFromUS7442 .recordedProcedureFromUS7442 recordedProcedureFromUS7442_every_paragraph (.grantJurisdictionUS7442 true true true true)
  | .sitAtUS7445 => interpretationOf library recordedProcedureFromUS7442Code recordedProcedureFromUS7442Plan
      .recordedProcedureFromUS7442 .recordedProcedureFromUS7442 recordedProcedureFromUS7442_every_paragraph (.sitAtUS7445 true)
  | .evidenceRulesUS7453 => interpretationOf library recordedProcedureFromUS7442Code recordedProcedureFromUS7442Plan
      .recordedProcedureFromUS7442 .recordedProcedureFromUS7442 recordedProcedureFromUS7442_every_paragraph (.evidenceRulesUS7453 true)
  | .hearingNoticeUS7458 => interpretationOf library recordedProcedureFromUS7442Code recordedProcedureFromUS7442Plan
      .recordedProcedureFromUS7442 .recordedProcedureFromUS7442 recordedProcedureFromUS7442_every_paragraph (.hearingNoticeUS7458 true true)
  | .publishedProofUS7462 => interpretationOf library recordedProcedureFromUS7442Code recordedProcedureFromUS7442Plan
      .recordedProcedureFromUS7442 .recordedProcedureFromUS7442 recordedProcedureFromUS7442_every_paragraph (.publishedProofUS7462 true)
  | .administrativeAuthorityUS7470 => interpretationOf library recordedProcedureFromUS7442Code recordedProcedureFromUS7442Plan
      .recordedProcedureFromUS7442 .recordedProcedureFromUS7442 recordedProcedureFromUS7442_every_paragraph (.administrativeAuthorityUS7470 true false)
  | .spendingUS7472 => interpretationOf library recordedProcedureFromUS7442Code recordedProcedureFromUS7442Plan
      .recordedProcedureFromUS7442 .recordedProcedureFromUS7442 recordedProcedureFromUS7442_every_paragraph (.spendingUS7472 true)
  | .recordChargeUS7474 => interpretationOf library recordedProcedureFromUS7442Code recordedProcedureFromUS7442Plan
      .recordedProcedureFromUS7442 .recordedProcedureFromUS7442 recordedProcedureFromUS7442_every_paragraph (.recordChargeUS7474 125 125)
  | .changeSecretaryUS7484 => interpretationOf library recordedProcedureFromUS7442Code recordedProcedureFromUS7442Plan
      .recordedProcedureFromUS7442 .recordedProcedureFromUS7442 recordedProcedureFromUS7442_every_paragraph (.changeSecretaryUS7484 true)
  | .concessionCA19702 => interpretationOf library recordedProcedureFromUS7442Code recordedProcedureFromUS7442Plan
      .recordedProcedureFromUS7442 .recordedProcedureFromUS7442 recordedProcedureFromUS7442_every_paragraph (.concessionCA19702 true)
  | .omittedReturnCA19703 => interpretationOf library recordedProcedureFromUS7442Code recordedProcedureFromUS7442Plan
      .recordedProcedureFromUS7442 .recordedProcedureFromUS7442 recordedProcedureFromUS7442_every_paragraph (.omittedReturnCA19703 true)
  | .limitationCACA19704 => interpretationOf library recordedProcedureFromUS7442Code recordedProcedureFromUS7442Plan
      .recordedProcedureFromUS7442 .recordedProcedureFromUS7442 recordedProcedureFromUS7442_every_paragraph (.limitationCACA19704 ⟨2025,4,16⟩)
  | .staffUS8004 => interpretationOf library recordedProcedureFromUS7442Code recordedProcedureFromUS7442Plan
      .recordedProcedureFromUS7442 .recordedProcedureFromUS7442 recordedProcedureFromUS7442_every_paragraph (.staffUS8004 true)
  | .paidUS8005 => interpretationOf library recordedProcedureFromUS7442Code recordedProcedureFromUS7442Plan
      .recordedProcedureFromUS7442 .recordedProcedureFromUS7442 recordedProcedureFromUS7442_every_paragraph (.paidUS8005 15000 true)
  | .exclusiveCoalUS9708 => interpretationOf library recordedProcedureFromUS7442Code recordedProcedureFromUS7442Plan
      .recordedProcedureFromUS7442 .recordedProcedureFromUS7442 recordedProcedureFromUS7442_every_paragraph (.exclusiveCoalUS9708 ⟨2025,4,16⟩)
  | .disregardUS9722 => interpretationOf library recordedProcedureFromUS7442Code recordedProcedureFromUS7442Plan
      .recordedProcedureFromUS7442 .recordedProcedureFromUS7442 recordedProcedureFromUS7442_every_paragraph (.disregardUS9722 true 125 125)
  | .committeeCA19546 => interpretationOf library recordedProcedureFromUS7442Code recordedProcedureFromUS7442Plan
      .recordedProcedureFromUS7442 .recordedProcedureFromUS7442 recordedProcedureFromUS7442_every_paragraph (.committeeCA19546 true true true true)
  | .juriesCA19548_4 => interpretationOf library recordedProcedureFromUS7442Code recordedProcedureFromUS7442Plan
      .recordedProcedureFromUS7442 .recordedProcedureFromUS7442 recordedProcedureFromUS7442_every_paragraph (.juriesCA19548_4 true)
  | .governmentCostsCA19562 => interpretationOf library recordedProcedureFromUS7442Code recordedProcedureFromUS7442Plan
      .recordedProcedureFromUS7442 .recordedProcedureFromUS7442 recordedProcedureFromUS7442_every_paragraph (.governmentCostsCA19562 true 15000)
  | .statisticsCA19563 => interpretationOf library recordedProcedureFromUS7442Code recordedProcedureFromUS7442Plan
      .recordedProcedureFromUS7442 .recordedProcedureFromUS7442 recordedProcedureFromUS7442_every_paragraph (.statisticsCA19563 true true)
  | .otherCollectionsCA19566 => interpretationOf library recordedProcedureFromUS7442Code recordedProcedureFromUS7442Plan
      .recordedProcedureFromUS7442 .recordedProcedureFromUS7442 recordedProcedureFromUS7442_every_paragraph (.otherCollectionsCA19566 true)
  | .individualRecordsCA19570 => interpretationOf library recordedProcedureFromUS7442Code recordedProcedureFromUS7442Plan
      .recordedProcedureFromUS7442 .recordedProcedureFromUS7442 recordedProcedureFromUS7442_every_paragraph (.individualRecordsCA19570 true)
  | .eachFundUS6032 => interpretationOf library recordedProcedureFromUS7442Code recordedProcedureFromUS7442Plan
      .recordedProcedureFromUS7442 .recordedProcedureFromUS7442 recordedProcedureFromUS7442_every_paragraph (.eachFundUS6032 true)
  | .assignmentUS6038E => interpretationOf library recordedProcedureFromUS7442Code recordedProcedureFromUS7442Plan
      .recordedProcedureFromUS7442 .recordedProcedureFromUS7442 recordedProcedureFromUS7442_every_paragraph (.assignmentUS6038E 125)
  | .oilRecordsUS6117 => interpretationOf library recordedProcedureFromUS7442Code recordedProcedureFromUS7442Plan
      .recordedProcedureFromUS7442 .recordedProcedureFromUS7442 recordedProcedureFromUS7442_every_paragraph (.oilRecordsUS6117 true)
  | .othersUS6723 => interpretationOf library recordedProcedureFromUS7442Code recordedProcedureFromUS7442Plan
      .recordedProcedureFromUS7442 .recordedProcedureFromUS7442 recordedProcedureFromUS7442_every_paragraph (.othersUS6723 2025)
  | .certificationCA19141 => interpretationOf library recordedProcedureFromUS7442Code recordedProcedureFromUS7442Plan
      .recordedProcedureFromUS7442 .recordedProcedureFromUS7442 recordedProcedureFromUS7442_every_paragraph (.certificationCA19141 125 true)
  | .priceComparisonsUS9819 => interpretationOf library recordedInsuranceCode recordedInsurancePlan
      .recordedInsurance .recordedInsurance recordedInsurance_every_paragraph (.priceComparisonsUS9819 true true true)
  | .regulateUS9833 => interpretationOf library recordedInsuranceCode recordedInsurancePlan
      .recordedInsurance .recordedInsurance recordedInsurance_every_paragraph (.regulateUS9833 true)
  | .taxesAssessedOrAssessableCA12005 => interpretationOf library recordedInsuranceCode recordedInsurancePlan
      .recordedInsurance .recordedInsurance recordedInsurance_every_paragraph (.taxesAssessedOrAssessableCA12005 true)
  | .transitionalCA12202_1 => interpretationOf library recordedInsuranceCode recordedInsurancePlan
      .recordedInsurance .recordedInsurance recordedInsurance_every_paragraph (.transitionalCA12202_1 125)
  | .managedOperativeCA12242 => interpretationOf library recordedInsuranceCode recordedInsurancePlan
      .recordedInsurance .recordedInsurance recordedInsurance_every_paragraph (.managedOperativeCA12242 125)
  | .retaliatoryAssessCA12288 => interpretationOf library recordedInsuranceCode recordedInsurancePlan
      .recordedInsurance .recordedInsurance recordedInsurance_every_paragraph (.retaliatoryAssessCA12288 true)
  | .businessEndCA12495 => interpretationOf library recordedInsuranceCode recordedInsurancePlan
      .recordedInsurance .recordedInsurance recordedInsurance_every_paragraph (.businessEndCA12495 true)
  | .territorialJurisdictionCA12833 => interpretationOf library recordedInsuranceCode recordedInsurancePlan
      .recordedInsurance .recordedInsurance recordedInsurance_every_paragraph (.territorialJurisdictionCA12833 true)
  | .suspensionProofCA12834 => interpretationOf library recordedInsuranceCode recordedInsurancePlan
      .recordedInsurance .recordedInsurance recordedInsurance_every_paragraph (.suspensionProofCA12834 true)
  | .believedIllegalCA12952 => interpretationOf library recordedInsuranceCode recordedInsurancePlan
      .recordedInsurance .recordedInsurance recordedInsurance_every_paragraph (.believedIllegalCA12952 true)
  | .antiInjunctionCA13101 => interpretationOf library recordedInsuranceCode recordedInsurancePlan
      .recordedInsurance .recordedInsurance recordedInsurance_every_paragraph (.antiInjunctionCA13101 true)
  | .drawFundCA13152 => interpretationOf library recordedInsuranceCode recordedInsurancePlan
      .recordedInsurance .recordedInsurance recordedInsurance_every_paragraph (.drawFundCA13152 true)
  | .nonadmittedNameCA13201 => interpretationOf library recordedInsuranceCode recordedInsurancePlan
      .recordedInsurance .recordedInsurance recordedInsurance_every_paragraph (.nonadmittedNameCA13201 true)
  | .suspendedCA100_05 => interpretationOf library recordedInsuranceCode recordedInsurancePlan
      .recordedInsurance .recordedInsurance recordedInsurance_every_paragraph (.suspendedCA100_05 125)
  | .residualBenefitCA97_361 => interpretationOf library recordedInsuranceCode recordedInsurancePlan
      .recordedInsurance .recordedInsurance recordedInsurance_every_paragraph (.residualBenefitCA97_361 true)
  | .passthroughCA98_2 => interpretationOf library recordedInsuranceCode recordedInsurancePlan
      .recordedInsurance .recordedInsurance recordedInsurance_every_paragraph (.passthroughCA98_2 125)
  | .earlierChangeCA99_2 => interpretationOf library recordedInsuranceCode recordedInsurancePlan
      .recordedInsurance .recordedInsurance recordedInsurance_every_paragraph (.earlierChangeCA99_2 ⟨2025,4,16⟩ ⟨2025,4,16⟩ true)
  | .collectedCA61035 => interpretationOf library recordedInsuranceCode recordedInsurancePlan
      .recordedInsurance .recordedInsurance recordedInsurance_every_paragraph (.collectedCA61035 2025)
  | .personalDebtCA13530 => interpretationOf library recordedEstateCode recordedEstatePlan
      .recordedEstate .recordedEstate recordedEstate_every_paragraph (.personalDebtCA13530 125 125)
  | .remittanceCA13533 => interpretationOf library recordedEstateCode recordedEstatePlan
      .recordedEstate .recordedEstate recordedEstate_every_paragraph (.remittanceCA13533 125)
  | .collectAsTaxCA13552 => interpretationOf library recordedEstateCode recordedEstatePlan
      .recordedEstate .recordedEstate recordedEstate_every_paragraph (.collectAsTaxCA13552 15000 125 125)
  | .copyBondCA13556 => interpretationOf library recordedEstateCode recordedEstatePlan
      .recordedEstate .recordedEstate recordedEstate_every_paragraph (.copyBondCA13556 true)
  | .interstateSuitCA13683 => interpretationOf library recordedEstateCode recordedEstatePlan
      .recordedEstate .recordedEstate recordedEstate_every_paragraph (.interstateSuitCA13683 true true true)
  | .uniformConstructionCA13810_2 => interpretationOf library recordedEstateCode recordedEstatePlan
      .recordedEstate .recordedEstate recordedEstate_every_paragraph (.uniformConstructionCA13810_2 true)
  | .uniformCompromiseCA13810_3 => interpretationOf library recordedEstateCode recordedEstatePlan
      .recordedEstate .recordedEstate recordedEstate_every_paragraph (.uniformCompromiseCA13810_3 true)
  | .uniformDomicileCA13820_11 => interpretationOf library recordedEstateCode recordedEstatePlan
      .recordedEstate .recordedEstate recordedEstate_every_paragraph (.uniformDomicileCA13820_11 true)
  | .titleInterstateCA13820_12 => interpretationOf library recordedEstateCode recordedEstatePlan
      .recordedEstate .recordedEstate recordedEstate_every_paragraph (.titleInterstateCA13820_12 true)
  | .federalEvidenceCA13830_7 => interpretationOf library recordedEstateCode recordedEstatePlan
      .recordedEstate .recordedEstate recordedEstate_every_paragraph (.federalEvidenceCA13830_7 true)
  | .controllerCA14101 => interpretationOf library recordedEstateCode recordedEstatePlan
      .recordedEstate .recordedEstate recordedEstate_every_paragraph (.controllerCA14101 true)
  | .employingCA14102 => interpretationOf library recordedEstateCode recordedEstatePlan
      .recordedEstate .recordedEstate recordedEstate_every_paragraph (.employingCA14102 true)
  | .ruleMakingCA14103 => interpretationOf library recordedEstateCode recordedEstatePlan
      .recordedEstate .recordedEstate recordedEstate_every_paragraph (.ruleMakingCA14103 true)
  | .requestedLawCA14104 => interpretationOf library recordedEstateCode recordedEstatePlan
      .recordedEstate .recordedEstate recordedEstate_every_paragraph (.requestedLawCA14104 true)
  | .hearingsCA14201 => interpretationOf library recordedEstateCode recordedEstatePlan
      .recordedEstate .recordedEstate recordedEstate_every_paragraph (.hearingsCA14201 true)
  | .titleLawCA16700 => interpretationOf library recordedEstateCode recordedEstatePlan
      .recordedEstate .recordedEstate recordedEstate_every_paragraph (.titleLawCA16700 true)
  | .beneficiaryCA16753 => interpretationOf library recordedEstateCode recordedEstatePlan
      .recordedEstate .recordedEstate recordedEstate_every_paragraph (.beneficiaryCA16753 125)
  | .officeCA16900 => interpretationOf library recordedEstateCode recordedEstatePlan
      .recordedEstate .recordedEstate recordedEstate_every_paragraph (.officeCA16900 true)
  | .gstEmployeesCA16901 => interpretationOf library recordedEstateCode recordedEstatePlan
      .recordedEstate .recordedEstate recordedEstate_every_paragraph (.gstEmployeesCA16901 true)
  | .gstRegulationCA16902 => interpretationOf library recordedEstateCode recordedEstatePlan
      .recordedEstate .recordedEstate recordedEstate_every_paragraph (.gstRegulationCA16902 true)
  | .selfAppearCA16905 => interpretationOf library recordedEstateCode recordedEstatePlan
      .recordedEstate .recordedEstate recordedEstate_every_paragraph (.selfAppearCA16905 true)
  | .clearedCA16950 => interpretationOf library recordedEstateCode recordedEstatePlan
      .recordedEstate .recordedEstate recordedEstate_every_paragraph (.clearedCA16950 true 125)
  | .successorCA482_1 => interpretationOf library recordedEstateCode recordedEstatePlan
      .recordedEstate .recordedEstate recordedEstate_every_paragraph (.successorCA482_1 true)
  | .inquiryCA484 => interpretationOf library recordedEstateCode recordedEstatePlan
      .recordedEstate .recordedEstate recordedEstate_every_paragraph (.inquiryCA484 true)
  | .insurerEvidenceCA487 => interpretationOf library recordedEstateCode recordedEstatePlan
      .recordedEstate .recordedEstate recordedEstate_every_paragraph (.insurerEvidenceCA487 true)
  | .giftCeilingUS2524 => interpretationOf library recordedEstateCode recordedEstatePlan
      .recordedEstate .recordedEstate recordedEstate_every_paragraph (.giftCeilingUS2524 15000 125)
  | .defaultCertificateCA23305d => interpretationOf library recordedIncomeCode recordedIncomePlan
      .recordedIncome .recordedIncome recordedIncome_every_paragraph (.defaultCertificateCA23305d true)
  | .partsCA19501 => interpretationOf library recordedIncomeCode recordedIncomePlan
      .recordedIncome .recordedIncome recordedIncome_every_paragraph (.partsCA19501 "Oak County")
  | .officesCA19502 => interpretationOf library recordedIncomeCode recordedIncomePlan
      .recordedIncome .recordedIncome recordedIncome_every_paragraph (.officesCA19502 true)
  | .boardStaffCA19505 => interpretationOf library recordedIncomeCode recordedIncomePlan
      .recordedIncome .recordedIncome recordedIncome_every_paragraph (.boardStaffCA19505 true)
  | .temporaryCA19507 => interpretationOf library recordedIncomeCode recordedIncomePlan
      .recordedIncome .recordedIncome recordedIncome_every_paragraph (.temporaryCA19507 true true true)
  | .travelExpensesCA19508 => interpretationOf library recordedIncomeCode recordedIncomePlan
      .recordedIncome .recordedIncome recordedIncome_every_paragraph (.travelExpensesCA19508 true 125)
  | .faithfulStaffCA19509 => interpretationOf library recordedIncomeCode recordedIncomePlan
      .recordedIncome .recordedIncome recordedIncome_every_paragraph (.faithfulStaffCA19509 true)
  | .staffOathCA19511 => interpretationOf library recordedIncomeCode recordedIncomePlan
      .recordedIncome .recordedIncome recordedIncome_every_paragraph (.staffOathCA19511 true)
  | .claimsToEDDCA19519 => interpretationOf library recordedIncomeCode recordedIncomePlan
      .recordedIncome .recordedIncome recordedIncome_every_paragraph (.claimsToEDDCA19519 true)
  | .boardRewardCA19525 => interpretationOf library recordedIncomeCode recordedIncomePlan
      .recordedIncome .recordedIncome recordedIncome_every_paragraph (.boardRewardCA19525 true true 125)
  | .retentionCA19530 => interpretationOf library recordedIncomeCode recordedIncomePlan
      .recordedIncome .recordedIncome recordedIncome_every_paragraph (.retentionCA19530 true ⟨2025,4,16⟩ ⟨2025,4,16⟩ true)
  | .marriedLineCA19583 => interpretationOf library recordedIncomeCode recordedIncomePlan
      .recordedIncome .recordedIncome recordedIncome_every_paragraph (.marriedLineCA19583 true)
  | .mailedFormsCA19584 => interpretationOf library recordedIncomeCode recordedIncomePlan
      .recordedIncome .recordedIncome recordedIncome_every_paragraph (.mailedFormsCA19584 true)
  | .reimburseCA19592 => interpretationOf library recordedIncomeCode recordedIncomePlan
      .recordedIncome .recordedIncome recordedIncome_every_paragraph (.reimburseCA19592 125)
  | .transmitCA19601 => interpretationOf library recordedIncomeCode recordedIncomePlan
      .recordedIncome .recordedIncome recordedIncome_every_paragraph (.transmitCA19601 125)
  | .warrantsCA19603 => interpretationOf library recordedIncomeCode recordedIncomePlan
      .recordedIncome .recordedIncome recordedIncome_every_paragraph (.warrantsCA19603 true)
  | .independentCA19801 => interpretationOf library recordedIncomeCode recordedIncomePlan
      .recordedIncome .recordedIncome recordedIncome_every_paragraph (.independentCA19801 true)
  | .excludeCA23808 => interpretationOf library recordedIncomeCode recordedIncomePlan
      .recordedIncome .recordedIncome recordedIncome_every_paragraph (.excludeCA23808 125)
  | .barredOrgCA24357_5 => interpretationOf library recordedIncomeCode recordedIncomePlan
      .recordedIncome .recordedIncome recordedIncome_every_paragraph (.barredOrgCA24357_5 true)
  | .retainedLifeRuleCA17567 => interpretationOf library recordedIncomeCode recordedIncomePlan
      .recordedIncome .recordedIncome recordedIncome_every_paragraph (.retainedLifeRuleCA17567 true)
  | .livestockCA24661_5 => interpretationOf library recordedIncomeCode recordedIncomePlan
      .recordedIncome .recordedIncome recordedIncome_every_paragraph (.livestockCA24661_5 true)
  | .retainedForFirmCA24670 => interpretationOf library recordedIncomeCode recordedIncomePlan
      .recordedIncome .recordedIncome recordedIncome_every_paragraph (.retainedForFirmCA24670 true)
  | .compactCA25138 => interpretationOf library recordedIncomeCode recordedIncomePlan
      .recordedIncome .recordedIncome recordedIncome_every_paragraph (.compactCA25138 125)
  | .actNameCA25139 => interpretationOf library recordedIncomeCode recordedIncomePlan
      .recordedIncome .recordedIncome recordedIncome_every_paragraph (.actNameCA25139 125)
  | .publicBankCA23701aa => interpretationOf library recordedIncomeCode recordedIncomePlan
      .recordedIncome .recordedIncome recordedIncome_every_paragraph (.publicBankCA23701aa true)
  | .instrumentalityIncomeCA23711_5 => interpretationOf library recordedIncomeCode recordedIncomePlan
      .recordedIncome .recordedIncome recordedIncome_every_paragraph (.instrumentalityIncomeCA23711_5 true)
  | .noFundingTaxCA17509 => interpretationOf library recordedIncomeCode recordedIncomePlan
      .recordedIncome .recordedIncome recordedIncome_every_paragraph (.noFundingTaxCA17509 "Oak County")
  | .outreach86CA189 => interpretationOf library recordedIncomeCode recordedIncomePlan
      .recordedIncome .recordedIncome recordedIncome_every_paragraph (.outreach86CA189 true)
  | .payeeCA19005 => interpretationOf library recordedIncomeCode recordedIncomePlan
      .recordedIncome .recordedIncome recordedIncome_every_paragraph (.payeeCA19005 true)
  | .consequencesCA19010 => interpretationOf library recordedIncomeCode recordedIncomePlan
      .recordedIncome .recordedIncome recordedIncome_every_paragraph (.consequencesCA19010 true)
  | .identifyMilitaryCA205_6 => interpretationOf library recordedIncomeCode recordedIncomePlan
      .recordedIncome .recordedIncome recordedIncome_every_paragraph (.identifyMilitaryCA205_6 true)
  | .oldVehicleCA17256 => interpretationOf library recordedIncomeCode recordedIncomePlan
      .recordedIncome .recordedIncome recordedIncome_every_paragraph (.oldVehicleCA17256 125)
  | .alaskaCA24355_3 => interpretationOf library recordedIncomeCode recordedIncomePlan
      .recordedIncome .recordedIncome recordedIncome_every_paragraph (.alaskaCA24355_3 true)
  | .rentToOwnCA24355_4 => interpretationOf library recordedIncomeCode recordedIncomePlan
      .recordedIncome .recordedIncome recordedIncome_every_paragraph (.rentToOwnCA24355_4 true)
  | .disasterCA17279_6 => interpretationOf library recordedIncomeCode recordedIncomePlan
      .recordedIncome .recordedIncome recordedIncome_every_paragraph (.disasterCA17279_6 125)
  | .no844CA18037_5 => interpretationOf library recordedIncomeCode recordedIncomePlan
      .recordedIncome .recordedIncome recordedIncome_every_paragraph (.no844CA18037_5 true)
  | .caDealerMarkCA24905_5 => interpretationOf library recordedIncomeFrom24905_5Code recordedIncomeFrom24905_5Plan
      .recordedIncomeFrom24905_5 .recordedIncomeFrom24905_5 recordedIncomeFrom24905_5_every_paragraph (.caDealerMarkCA24905_5 125)
  | .company844CA24950_5 => interpretationOf library recordedIncomeFrom24905_5Code recordedIncomeFrom24905_5Plan
      .recordedIncomeFrom24905_5 .recordedIncomeFrom24905_5 recordedIncomeFrom24905_5_every_paragraph (.company844CA24950_5 true)
  | .noPublicLaw126CA24990_1 => interpretationOf library recordedIncomeFrom24905_5Code recordedIncomeFrom24905_5Plan
      .recordedIncomeFrom24905_5 .recordedIncomeFrom24905_5 recordedIncomeFrom24905_5_every_paragraph (.noPublicLaw126CA24990_1 true)
  | .olderRevisionCA24344_7 => interpretationOf library recordedIncomeFrom24905_5Code recordedIncomeFrom24905_5Plan
      .recordedIncomeFrom24905_5 .recordedIncomeFrom24905_5 recordedIncomeFrom24905_5_every_paragraph (.olderRevisionCA24344_7 2025)
  | .educationCoordinationCA17201_7 => interpretationOf library recordedIncomeFrom24905_5Code recordedIncomeFrom24905_5Plan
      .recordedIncomeFrom24905_5 .recordedIncomeFrom24905_5 recordedIncomeFrom24905_5_every_paragraph (.educationCoordinationCA17201_7 125 125)
  | .debtObligationCA24363 => interpretationOf library recordedIncomeFrom24905_5Code recordedIncomeFrom24905_5Plan
      .recordedIncomeFrom24905_5 .recordedIncomeFrom24905_5 recordedIncomeFrom24905_5_every_paragraph (.debtObligationCA24363 true true true)
  | .surplusCA24406_6 => interpretationOf library recordedIncomeFrom24905_5Code recordedIncomeFrom24905_5Plan
      .recordedIncomeFrom24905_5 .recordedIncomeFrom24905_5 recordedIncomeFrom24905_5_every_paragraph (.surplusCA24406_6 125 125 125)

def catalog : List Code := [
  .grantJurisdictionUS7442, .sitAtUS7445, .evidenceRulesUS7453, .hearingNoticeUS7458, .publishedProofUS7462,
  .administrativeAuthorityUS7470, .spendingUS7472, .recordChargeUS7474, .changeSecretaryUS7484, .concessionCA19702,
  .omittedReturnCA19703, .limitationCACA19704, .staffUS8004, .paidUS8005, .exclusiveCoalUS9708,
  .disregardUS9722, .committeeCA19546, .juriesCA19548_4, .governmentCostsCA19562, .statisticsCA19563,
  .otherCollectionsCA19566, .individualRecordsCA19570, .eachFundUS6032, .assignmentUS6038E, .oilRecordsUS6117,
  .othersUS6723, .certificationCA19141, .priceComparisonsUS9819, .regulateUS9833, .taxesAssessedOrAssessableCA12005,
  .transitionalCA12202_1, .managedOperativeCA12242, .retaliatoryAssessCA12288, .businessEndCA12495, .territorialJurisdictionCA12833,
  .suspensionProofCA12834, .believedIllegalCA12952, .antiInjunctionCA13101, .drawFundCA13152, .nonadmittedNameCA13201,
  .suspendedCA100_05, .residualBenefitCA97_361, .passthroughCA98_2, .earlierChangeCA99_2, .collectedCA61035,
  .personalDebtCA13530, .remittanceCA13533, .collectAsTaxCA13552, .copyBondCA13556, .interstateSuitCA13683,
  .uniformConstructionCA13810_2, .uniformCompromiseCA13810_3, .uniformDomicileCA13820_11, .titleInterstateCA13820_12, .federalEvidenceCA13830_7,
  .controllerCA14101, .employingCA14102, .ruleMakingCA14103, .requestedLawCA14104, .hearingsCA14201,
  .titleLawCA16700, .beneficiaryCA16753, .officeCA16900, .gstEmployeesCA16901, .gstRegulationCA16902,
  .selfAppearCA16905, .clearedCA16950, .successorCA482_1, .inquiryCA484, .insurerEvidenceCA487,
  .giftCeilingUS2524, .defaultCertificateCA23305d, .partsCA19501, .officesCA19502, .boardStaffCA19505,
  .temporaryCA19507, .travelExpensesCA19508, .faithfulStaffCA19509, .staffOathCA19511, .claimsToEDDCA19519,
  .boardRewardCA19525, .retentionCA19530, .marriedLineCA19583, .mailedFormsCA19584, .reimburseCA19592,
  .transmitCA19601, .warrantsCA19603, .independentCA19801, .excludeCA23808, .barredOrgCA24357_5,
  .retainedLifeRuleCA17567, .livestockCA24661_5, .retainedForFirmCA24670, .compactCA25138, .actNameCA25139,
  .publicBankCA23701aa, .instrumentalityIncomeCA23711_5, .noFundingTaxCA17509, .outreach86CA189, .payeeCA19005,
  .consequencesCA19010, .identifyMilitaryCA205_6, .oldVehicleCA17256, .alaskaCA24355_3, .rentToOwnCA24355_4,
  .disasterCA17279_6, .no844CA18037_5, .caDealerMarkCA24905_5, .company844CA24950_5, .noPublicLaw126CA24990_1,
  .olderRevisionCA24344_7, .educationCoordinationCA17201_7, .debtObligationCA24363, .surplusCA24406_6]
end TaxLaw.SingleDecisionsRecordedProcedureFromUS7442Law
