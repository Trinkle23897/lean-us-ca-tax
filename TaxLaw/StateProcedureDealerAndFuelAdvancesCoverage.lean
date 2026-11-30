import TaxLaw.StateProcedureDealerAndFuelAdvancesRules
namespace TaxLaw.StateProcedureDealerAndFuelAdvancesLaw
open Lean
open TaxLaw.StateProcedureLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def dealerAndFuelAdvancesCode : DealerAndFuelAdvancesQuestion → Code
  | .ca6470 .. => .ca6470
  | .ca6471 .. => .ca6471
  | .ca6471x4 .. => .ca6471x4
  | .ca6471x6 .. => .ca6471x6
  | .ca6472 .. => .ca6472
  | .ca6473 .. => .ca6473
  | .ca6474 .. => .ca6474
  | .ca6476 .. => .ca6476
  | .ca6477 .. => .ca6477
  | .ca6478 .. => .ca6478
  | .ca6479 .. => .ca6479
  | .ca7659 .. => .ca7659
  | .ca7659x1 .. => .ca7659x1
  | .ca7659x2 .. => .ca7659x2
  | .ca7659x3 .. => .ca7659x3
  | .ca7659x4 .. => .ca7659x4
  | .ca7659x5 .. => .ca7659x5
  | .ca7659x6 .. => .ca7659x6
  | .ca7659x7 .. => .ca7659x7
  | .ca7659x8 .. => .ca7659x8

theorem dealerAndFuelAdvances_every_paragraph (x : DealerAndFuelAdvancesQuestion) :
    coveredRows (dealerAndFuelAdvancesPlan x) (dealerAndFuelAdvancesCode x).words ∧
    consequence ⟨dealerAndFuelAdvancesCode x,some true,.dealerAndFuelAdvances x⟩ = .effect (.dealerAndFuelAdvances (decidePlan (dealerAndFuelAdvancesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def electronicAndAdvancePaymentCode : ElectronicAndAdvancePaymentQuestion → Code
  | .ca30190 .. => .ca30190
  | .ca32260 .. => .ca32260
  | .ca40067 .. => .ca40067
  | .ca41060 .. => .ca41060
  | .ca43170 .. => .ca43170
  | .ca45160 .. => .ca45160
  | .ca46160 .. => .ca46160
  | .ca50112x7 .. => .ca50112x7
  | .ca55050 .. => .ca55050
  | .ca60250 .. => .ca60250
  | .ca7659x9 .. => .ca7659x9
  | .ca8760 .. => .ca8760
  | .ca6479x3 .. => .ca6479x3

theorem electronicAndAdvancePayment_every_paragraph (x : ElectronicAndAdvancePaymentQuestion) :
    coveredRows (electronicAndAdvancePaymentPlan x) (electronicAndAdvancePaymentCode x).words ∧
    consequence ⟨electronicAndAdvancePaymentCode x,some true,.electronicAndAdvancePayment x⟩ = .effect (.electronicAndAdvancePayment (decidePlan (electronicAndAdvancePaymentPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def salesElectronicFilingCode : SalesElectronicFilingQuestion → Code
  | .ca6479x31 .. => .ca6479x31
  | .ca6479x4 .. => .ca6479x4
  | .ca6479x5 .. => .ca6479x5

theorem salesElectronicFiling_every_paragraph (x : SalesElectronicFilingQuestion) :
    coveredRows (salesElectronicFilingPlan x) (salesElectronicFilingCode x).words ∧
    consequence ⟨salesElectronicFilingCode x,some true,.salesElectronicFiling x⟩ = .effect (.salesElectronicFiling (decidePlan (salesElectronicFilingPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def complianceCollateralCode : ComplianceCollateralQuestion → Code
  | .ca6701 .. => .ca6701
  | .ca38501 .. => .ca38501
  | .ca8951 .. => .ca8951
  | .ca43102 .. => .ca43102
  | .ca45102 .. => .ca45102
  | .ca46401 .. => .ca46401
  | .ca50108x2 .. => .ca50108x2
  | .ca55022 .. => .ca55022
  | .ca6480x7 .. => .ca6480x7
  | .ca32102 .. => .ca32102
  | .ca60401 .. => .ca60401
  | .ca7486 .. => .ca7486
  | .ca32103 .. => .ca32103

theorem complianceCollateral_every_paragraph (x : ComplianceCollateralQuestion) :
    coveredRows (complianceCollateralPlan x) (complianceCollateralCode x).words ∧
    consequence ⟨complianceCollateralCode x,some true,.complianceCollateral x⟩ = .effect (.complianceCollateral (decidePlan (complianceCollateralPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def collateralAtCessationCode : CollateralAtCessationQuestion → Code
  | .ca6815 .. => .ca6815
  | .ca38565 .. => .ca38565
  | .ca8956 .. => .ca8956
  | .ca7487 .. => .ca7487
  | .ca60406 .. => .ca60406

theorem collateralAtCessation_every_paragraph (x : CollateralAtCessationQuestion) :
    coveredRows (collateralAtCessationPlan x) (collateralAtCessationCode x).words ∧
    consequence ⟨collateralAtCessationCode x,some true,.collateralAtCessation x⟩ = .effect (.collateralAtCessation (decidePlan (collateralAtCessationPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def deferredStampSecurityCode : DeferredStampSecurityQuestion → Code
  | .ca30142 .. => .ca30142

theorem deferredStampSecurity_every_paragraph (x : DeferredStampSecurityQuestion) :
    coveredRows (deferredStampSecurityPlan x) (deferredStampSecurityCode x).words ∧
    consequence ⟨deferredStampSecurityCode x,some true,.deferredStampSecurity x⟩ = .effect (.deferredStampSecurity (decidePlan (deferredStampSecurityPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def regulatedTradeBondsCode : RegulatedTradeBondsQuestion → Code
  | .ca30143 .. => .ca30143
  | .ca32104 .. => .ca32104
  | .ca30146 .. => .ca30146
  | .ca32106 .. => .ca32106
  | .ca30144 .. => .ca30144
  | .ca32107 .. => .ca32107

theorem regulatedTradeBonds_every_paragraph (x : RegulatedTradeBondsQuestion) :
    coveredRows (regulatedTradeBondsPlan x) (regulatedTradeBondsCode x).words ∧
    consequence ⟨regulatedTradeBondsCode x,some true,.regulatedTradeBonds x⟩ = .effect (.regulatedTradeBonds (decidePlan (regulatedTradeBondsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def tobaccoLicenseCode : TobaccoLicenseQuestion → Code
  | .ca30140 .. => .ca30140
  | .ca30140x1 .. => .ca30140x1
  | .ca30141 .. => .ca30141
  | .ca30147 .. => .ca30147
  | .ca30148 .. => .ca30148
  | .ca30149 .. => .ca30149
  | .ca30151 .. => .ca30151
  | .ca30155 .. => .ca30155
  | .ca30156 .. => .ca30156
  | .ca30157 .. => .ca30157
  | .ca30158 .. => .ca30158
  | .ca30159 .. => .ca30159

theorem tobaccoLicense_every_paragraph (x : TobaccoLicenseQuestion) :
    coveredRows (tobaccoLicensePlan x) (tobaccoLicenseCode x).words ∧
    consequence ⟨tobaccoLicenseCode x,some true,.tobaccoLicense x⟩ = .effect (.tobaccoLicense (decidePlan (tobaccoLicensePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def alcoholTaxPermitsCode : AlcoholTaxPermitsQuestion → Code
  | .ca32101 .. => .ca32101
  | .ca32109 .. => .ca32109
  | .ca32110 .. => .ca32110
  | .ca32111 .. => .ca32111

theorem alcoholTaxPermits_every_paragraph (x : AlcoholTaxPermitsQuestion) :
    coveredRows (alcoholTaxPermitsPlan x) (alcoholTaxPermitsCode x).words ∧
    consequence ⟨alcoholTaxPermitsCode x,some true,.alcoholTaxPermits x⟩ = .effect (.alcoholTaxPermits (decidePlan (alcoholTaxPermitsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def urgentCollectionAssessmentCode : UrgentCollectionAssessmentQuestion → Code
  | .ca30242 .. => .ca30242
  | .ca30241 .. => .ca30241
  | .ca32311 .. => .ca32311
  | .ca38432 .. => .ca38432
  | .ca38431 .. => .ca38431
  | .ca43350 .. => .ca43350
  | .ca45351 .. => .ca45351
  | .ca46301 .. => .ca46301
  | .ca50120x1 .. => .ca50120x1
  | .ca55101 .. => .ca55101
  | .ca60331 .. => .ca60331
  | .ca60330 .. => .ca60330
  | .ca7699 .. => .ca7699
  | .ca7698 .. => .ca7698
  | .ca8827 .. => .ca8827
  | .ca8826 .. => .ca8826
  | .ca6537 .. => .ca6537
  | .ca6536 .. => .ca6536
  | .ca30174 .. => .ca30174

theorem urgentCollectionAssessment_every_paragraph (x : UrgentCollectionAssessmentQuestion) :
    coveredRows (urgentCollectionAssessmentPlan x) (urgentCollectionAssessmentCode x).words ∧
    consequence ⟨urgentCollectionAssessmentCode x,some true,.urgentCollectionAssessment x⟩ = .effect (.urgentCollectionAssessment (decidePlan (urgentCollectionAssessmentPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def urgentPetitionCode : UrgentPetitionQuestion → Code
  | .ca30243 .. => .ca30243
  | .ca32312 .. => .ca32312
  | .ca38433 .. => .ca38433
  | .ca43351 .. => .ca43351
  | .ca45352 .. => .ca45352
  | .ca46302 .. => .ca46302
  | .ca50120x2 .. => .ca50120x2
  | .ca55102 .. => .ca55102
  | .ca60332 .. => .ca60332
  | .ca7700 .. => .ca7700
  | .ca8828 .. => .ca8828
  | .ca6538 .. => .ca6538
  | .ca30175 .. => .ca30175

theorem urgentPetition_every_paragraph (x : UrgentPetitionQuestion) :
    coveredRows (urgentPetitionPlan x) (urgentPetitionCode x).words ∧
    consequence ⟨urgentPetitionCode x,some true,.urgentPetition x⟩ = .effect (.urgentPetition (decidePlan (urgentPetitionPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .ca6470 => interpretationOf library dealerAndFuelAdvancesCode dealerAndFuelAdvancesPlan
      .dealerAndFuelAdvances .dealerAndFuelAdvances dealerAndFuelAdvances_every_paragraph (.ca6470 selectedSales)
  | .ca6471 => interpretationOf library dealerAndFuelAdvancesCode dealerAndFuelAdvancesPlan
      .dealerAndFuelAdvances .dealerAndFuelAdvances dealerAndFuelAdvances_every_paragraph (.ca6471 selectedSales)
  | .ca6471x4 => interpretationOf library dealerAndFuelAdvancesCode dealerAndFuelAdvancesPlan
      .dealerAndFuelAdvances .dealerAndFuelAdvances dealerAndFuelAdvances_every_paragraph (.ca6471x4 (exemptDealerExample true 22500001))
  | .ca6471x6 => interpretationOf library dealerAndFuelAdvancesCode dealerAndFuelAdvancesPlan
      .dealerAndFuelAdvances .dealerAndFuelAdvances dealerAndFuelAdvances_every_paragraph (.ca6471x6 (exemptDealerExample false 22500001))
  | .ca6472 => interpretationOf library dealerAndFuelAdvancesCode dealerAndFuelAdvancesPlan
      .dealerAndFuelAdvances .dealerAndFuelAdvances dealerAndFuelAdvances_every_paragraph (.ca6472 selectedSales)
  | .ca6473 => interpretationOf library dealerAndFuelAdvancesCode dealerAndFuelAdvancesPlan
      .dealerAndFuelAdvances .dealerAndFuelAdvances dealerAndFuelAdvances_every_paragraph (.ca6473 {selectedSales with amounts := [⟨3150000,some ⟨2025,6,24⟩⟩]})
  | .ca6474 => interpretationOf library dealerAndFuelAdvancesCode dealerAndFuelAdvancesPlan
      .dealerAndFuelAdvances .dealerAndFuelAdvances dealerAndFuelAdvances_every_paragraph (.ca6474 selectedSales)
  | .ca6476 => interpretationOf library dealerAndFuelAdvancesCode dealerAndFuelAdvancesPlan
      .dealerAndFuelAdvances .dealerAndFuelAdvances dealerAndFuelAdvances_every_paragraph (.ca6476 {selectedSales with amounts := [⟨3150000,some ⟨2025,6,25⟩⟩]})
  | .ca6477 => interpretationOf library dealerAndFuelAdvancesCode dealerAndFuelAdvancesPlan
      .dealerAndFuelAdvances .dealerAndFuelAdvances dealerAndFuelAdvances_every_paragraph (.ca6477 {selectedSales with negligentOrIntentionalDisregard := false})
  | .ca6478 => interpretationOf library dealerAndFuelAdvancesCode dealerAndFuelAdvancesPlan
      .dealerAndFuelAdvances .dealerAndFuelAdvances dealerAndFuelAdvances_every_paragraph (.ca6478 selectedSales)
  | .ca6479 => interpretationOf library dealerAndFuelAdvancesCode dealerAndFuelAdvancesPlan
      .dealerAndFuelAdvances .dealerAndFuelAdvances dealerAndFuelAdvances_every_paragraph (.ca6479 selectedSales)
  | .ca7659 => interpretationOf library dealerAndFuelAdvancesCode dealerAndFuelAdvancesPlan
      .dealerAndFuelAdvances .dealerAndFuelAdvances dealerAndFuelAdvances_every_paragraph (.ca7659 selectedSupplier)
  | .ca7659x1 => interpretationOf library dealerAndFuelAdvancesCode dealerAndFuelAdvancesPlan
      .dealerAndFuelAdvances .dealerAndFuelAdvances dealerAndFuelAdvances_every_paragraph (.ca7659x1 selectedSupplier)
  | .ca7659x2 => interpretationOf library dealerAndFuelAdvancesCode dealerAndFuelAdvancesPlan
      .dealerAndFuelAdvances .dealerAndFuelAdvances dealerAndFuelAdvances_every_paragraph (.ca7659x2 selectedSupplier)
  | .ca7659x3 => interpretationOf library dealerAndFuelAdvancesCode dealerAndFuelAdvancesPlan
      .dealerAndFuelAdvances .dealerAndFuelAdvances dealerAndFuelAdvances_every_paragraph (.ca7659x3 selectedSupplier)
  | .ca7659x4 => interpretationOf library dealerAndFuelAdvancesCode dealerAndFuelAdvancesPlan
      .dealerAndFuelAdvances .dealerAndFuelAdvances dealerAndFuelAdvances_every_paragraph (.ca7659x4 selectedSupplier)
  | .ca7659x5 => interpretationOf library dealerAndFuelAdvancesCode dealerAndFuelAdvancesPlan
      .dealerAndFuelAdvances .dealerAndFuelAdvances dealerAndFuelAdvances_every_paragraph (.ca7659x5 selectedSupplier)
  | .ca7659x6 => interpretationOf library dealerAndFuelAdvancesCode dealerAndFuelAdvancesPlan
      .dealerAndFuelAdvances .dealerAndFuelAdvances dealerAndFuelAdvances_every_paragraph (.ca7659x6 {selectedSupplier with amounts := [], negligentOrIntentionalDisregard := false})
  | .ca7659x7 => interpretationOf library dealerAndFuelAdvancesCode dealerAndFuelAdvancesPlan
      .dealerAndFuelAdvances .dealerAndFuelAdvances dealerAndFuelAdvances_every_paragraph (.ca7659x7 {selectedSupplier with amounts := []})
  | .ca7659x8 => interpretationOf library dealerAndFuelAdvancesCode dealerAndFuelAdvancesPlan
      .dealerAndFuelAdvances .dealerAndFuelAdvances dealerAndFuelAdvances_every_paragraph (.ca7659x8 selectedSupplier)
  | .ca30190 => interpretationOf library electronicAndAdvancePaymentCode electronicAndAdvancePaymentPlan
      .electronicAndAdvancePayment .electronicAndAdvancePayment electronicAndAdvancePayment_every_paragraph (.ca30190 electronicArrearsExample)
  | .ca32260 => interpretationOf library electronicAndAdvancePaymentCode electronicAndAdvancePaymentPlan
      .electronicAndAdvancePayment .electronicAndAdvancePayment electronicAndAdvancePayment_every_paragraph (.ca32260 electronicArrearsExample)
  | .ca40067 => interpretationOf library electronicAndAdvancePaymentCode electronicAndAdvancePaymentPlan
      .electronicAndAdvancePayment .electronicAndAdvancePayment electronicAndAdvancePayment_every_paragraph (.ca40067 electronicArrearsExample)
  | .ca41060 => interpretationOf library electronicAndAdvancePaymentCode electronicAndAdvancePaymentPlan
      .electronicAndAdvancePayment .electronicAndAdvancePayment electronicAndAdvancePayment_every_paragraph (.ca41060 electronicArrearsExample)
  | .ca43170 => interpretationOf library electronicAndAdvancePaymentCode electronicAndAdvancePaymentPlan
      .electronicAndAdvancePayment .electronicAndAdvancePayment electronicAndAdvancePayment_every_paragraph (.ca43170 electronicArrearsExample)
  | .ca45160 => interpretationOf library electronicAndAdvancePaymentCode electronicAndAdvancePaymentPlan
      .electronicAndAdvancePayment .electronicAndAdvancePayment electronicAndAdvancePayment_every_paragraph (.ca45160 electronicArrearsExample)
  | .ca46160 => interpretationOf library electronicAndAdvancePaymentCode electronicAndAdvancePaymentPlan
      .electronicAndAdvancePayment .electronicAndAdvancePayment electronicAndAdvancePayment_every_paragraph (.ca46160 electronicArrearsExample)
  | .ca50112x7 => interpretationOf library electronicAndAdvancePaymentCode electronicAndAdvancePaymentPlan
      .electronicAndAdvancePayment .electronicAndAdvancePayment electronicAndAdvancePayment_every_paragraph (.ca50112x7 electronicArrearsExample)
  | .ca55050 => interpretationOf library electronicAndAdvancePaymentCode electronicAndAdvancePaymentPlan
      .electronicAndAdvancePayment .electronicAndAdvancePayment electronicAndAdvancePayment_every_paragraph (.ca55050 electronicArrearsExample)
  | .ca60250 => interpretationOf library electronicAndAdvancePaymentCode electronicAndAdvancePaymentPlan
      .electronicAndAdvancePayment .electronicAndAdvancePayment electronicAndAdvancePayment_every_paragraph (.ca60250 electronicArrearsExample)
  | .ca7659x9 => interpretationOf library electronicAndAdvancePaymentCode electronicAndAdvancePaymentPlan
      .electronicAndAdvancePayment .electronicAndAdvancePayment electronicAndAdvancePayment_every_paragraph (.ca7659x9 transferOfAdvance)
  | .ca8760 => interpretationOf library electronicAndAdvancePaymentCode electronicAndAdvancePaymentPlan
      .electronicAndAdvancePayment .electronicAndAdvancePayment electronicAndAdvancePayment_every_paragraph (.ca8760 electronicArrearsExample)
  | .ca6479x3 => interpretationOf library electronicAndAdvancePaymentCode electronicAndAdvancePaymentPlan
      .electronicAndAdvancePayment .electronicAndAdvancePayment electronicAndAdvancePayment_every_paragraph (.ca6479x3 electronicArrearsExample)
  | .ca6479x31 => interpretationOf library salesElectronicFilingCode salesElectronicFilingPlan
      .salesElectronicFiling .salesElectronicFiling salesElectronicFiling_every_paragraph (.ca6479x31 transmittedSales)
  | .ca6479x4 => interpretationOf library salesElectronicFilingCode salesElectronicFilingPlan
      .salesElectronicFiling .salesElectronicFiling salesElectronicFiling_every_paragraph (.ca6479x4 ⟨true,"6479.3(e)",⟨true,true,false,true,false⟩⟩)
  | .ca6479x5 => interpretationOf library salesElectronicFilingCode salesElectronicFilingPlan
      .salesElectronicFiling .salesElectronicFiling salesElectronicFiling_every_paragraph (.ca6479x5 orderedDebit)
  | .ca6701 => interpretationOf library complianceCollateralCode complianceCollateralPlan
      .complianceCollateral .complianceCollateral complianceCollateral_every_paragraph (.ca6701 (securityExample "6701"))
  | .ca38501 => interpretationOf library complianceCollateralCode complianceCollateralPlan
      .complianceCollateral .complianceCollateral complianceCollateral_every_paragraph (.ca38501 (securityExample "38501"))
  | .ca8951 => interpretationOf library complianceCollateralCode complianceCollateralPlan
      .complianceCollateral .complianceCollateral complianceCollateral_every_paragraph (.ca8951 (securityExample "8951"))
  | .ca43102 => interpretationOf library complianceCollateralCode complianceCollateralPlan
      .complianceCollateral .complianceCollateral complianceCollateral_every_paragraph (.ca43102 (securityExample "43102"))
  | .ca45102 => interpretationOf library complianceCollateralCode complianceCollateralPlan
      .complianceCollateral .complianceCollateral complianceCollateral_every_paragraph (.ca45102 (securityExample "45102"))
  | .ca46401 => interpretationOf library complianceCollateralCode complianceCollateralPlan
      .complianceCollateral .complianceCollateral complianceCollateral_every_paragraph (.ca46401 (securityExample "46401"))
  | .ca50108x2 => interpretationOf library complianceCollateralCode complianceCollateralPlan
      .complianceCollateral .complianceCollateral complianceCollateral_every_paragraph (.ca50108x2 (securityExample "50108.2"))
  | .ca55022 => interpretationOf library complianceCollateralCode complianceCollateralPlan
      .complianceCollateral .complianceCollateral complianceCollateral_every_paragraph (.ca55022 (securityExample "55022"))
  | .ca6480x7 => interpretationOf library complianceCollateralCode complianceCollateralPlan
      .complianceCollateral .complianceCollateral complianceCollateral_every_paragraph (.ca6480x7 (securityExample "6480.7"))
  | .ca32102 => interpretationOf library complianceCollateralCode complianceCollateralPlan
      .complianceCollateral .complianceCollateral complianceCollateral_every_paragraph (.ca32102 (securityExample "32102"))
  | .ca60401 => interpretationOf library complianceCollateralCode complianceCollateralPlan
      .complianceCollateral .complianceCollateral complianceCollateral_every_paragraph (.ca60401 (securityExample "60401"))
  | .ca7486 => interpretationOf library complianceCollateralCode complianceCollateralPlan
      .complianceCollateral .complianceCollateral complianceCollateral_every_paragraph (.ca7486 (securityExample "7486"))
  | .ca32103 => interpretationOf library complianceCollateralCode complianceCollateralPlan
      .complianceCollateral .complianceCollateral complianceCollateral_every_paragraph (.ca32103 (securityExample "32103"))
  | .ca6815 => interpretationOf library collateralAtCessationCode collateralAtCessationPlan
      .collateralAtCessation .collateralAtCessation collateralAtCessation_every_paragraph (.ca6815 (appliedExample "6701"))
  | .ca38565 => interpretationOf library collateralAtCessationCode collateralAtCessationPlan
      .collateralAtCessation .collateralAtCessation collateralAtCessation_every_paragraph (.ca38565 (appliedExample "38501"))
  | .ca8956 => interpretationOf library collateralAtCessationCode collateralAtCessationPlan
      .collateralAtCessation .collateralAtCessation collateralAtCessation_every_paragraph (.ca8956 (appliedExample "8951"))
  | .ca7487 => interpretationOf library collateralAtCessationCode collateralAtCessationPlan
      .collateralAtCessation .collateralAtCessation collateralAtCessation_every_paragraph (.ca7487 (appliedExample "7486"))
  | .ca60406 => interpretationOf library collateralAtCessationCode collateralAtCessationPlan
      .collateralAtCessation .collateralAtCessation collateralAtCessation_every_paragraph (.ca60406 (appliedExample "60401"))
  | .ca30142 => interpretationOf library deferredStampSecurityCode deferredStampSecurityPlan
      .deferredStampSecurity .deferredStampSecurity deferredStampSecurity_every_paragraph (.ca30142 stampSecurityExample)
  | .ca30143 => interpretationOf library regulatedTradeBondsCode regulatedTradeBondsPlan
      .regulatedTradeBonds .regulatedTradeBonds regulatedTradeBonds_every_paragraph (.ca30143 ⟨true,true,some ⟨2025,12,16⟩⟩)
  | .ca32104 => interpretationOf library regulatedTradeBondsCode regulatedTradeBondsPlan
      .regulatedTradeBonds .regulatedTradeBonds regulatedTradeBonds_every_paragraph (.ca32104 ⟨true,true,some ⟨2025,12,16⟩⟩)
  | .ca30146 => interpretationOf library regulatedTradeBondsCode regulatedTradeBondsPlan
      .regulatedTradeBonds .regulatedTradeBonds regulatedTradeBonds_every_paragraph (.ca30146 treasuryExample)
  | .ca32106 => interpretationOf library regulatedTradeBondsCode regulatedTradeBondsPlan
      .regulatedTradeBonds .regulatedTradeBonds regulatedTradeBonds_every_paragraph (.ca32106 treasuryExample)
  | .ca30144 => interpretationOf library regulatedTradeBondsCode regulatedTradeBondsPlan
      .regulatedTradeBonds .regulatedTradeBonds regulatedTradeBonds_every_paragraph (.ca30144 disciplineExample)
  | .ca32107 => interpretationOf library regulatedTradeBondsCode regulatedTradeBondsPlan
      .regulatedTradeBonds .regulatedTradeBonds regulatedTradeBonds_every_paragraph (.ca32107 disciplineExample)
  | .ca30140 => interpretationOf library tobaccoLicenseCode tobaccoLicensePlan
      .tobaccoLicense .tobaccoLicense tobaccoLicense_every_paragraph (.ca30140 (tobaccoOfficeExample "30140"))
  | .ca30140x1 => interpretationOf library tobaccoLicenseCode tobaccoLicensePlan
      .tobaccoLicense .tobaccoLicense tobaccoLicense_every_paragraph (.ca30140x1 (tobaccoOfficeExample "30140.1"))
  | .ca30141 => interpretationOf library tobaccoLicenseCode tobaccoLicensePlan
      .tobaccoLicense .tobaccoLicense tobaccoLicense_every_paragraph (.ca30141 (tobaccoOfficeExample "30141"))
  | .ca30147 => interpretationOf library tobaccoLicenseCode tobaccoLicensePlan
      .tobaccoLicense .tobaccoLicense tobaccoLicense_every_paragraph (.ca30147 (tobaccoOfficeExample "30147"))
  | .ca30148 => interpretationOf library tobaccoLicenseCode tobaccoLicensePlan
      .tobaccoLicense .tobaccoLicense tobaccoLicense_every_paragraph (.ca30148 (licenseHearingExample "30148"))
  | .ca30149 => interpretationOf library tobaccoLicenseCode tobaccoLicensePlan
      .tobaccoLicense .tobaccoLicense tobaccoLicense_every_paragraph (.ca30149 (tobaccoOfficeExample "30149"))
  | .ca30151 => interpretationOf library tobaccoLicenseCode tobaccoLicensePlan
      .tobaccoLicense .tobaccoLicense tobaccoLicense_every_paragraph (.ca30151 (tobaccoOfficeExample "30151"))
  | .ca30155 => interpretationOf library tobaccoLicenseCode tobaccoLicensePlan
      .tobaccoLicense .tobaccoLicense tobaccoLicense_every_paragraph (.ca30155 (tobaccoOfficeExample "30155"))
  | .ca30156 => interpretationOf library tobaccoLicenseCode tobaccoLicensePlan
      .tobaccoLicense .tobaccoLicense tobaccoLicense_every_paragraph (.ca30156 (tobaccoOfficeExample "30156"))
  | .ca30157 => interpretationOf library tobaccoLicenseCode tobaccoLicensePlan
      .tobaccoLicense .tobaccoLicense tobaccoLicense_every_paragraph (.ca30157 (tobaccoOfficeExample "30157"))
  | .ca30158 => interpretationOf library tobaccoLicenseCode tobaccoLicensePlan
      .tobaccoLicense .tobaccoLicense tobaccoLicense_every_paragraph (.ca30158 (licenseHearingExample "30158"))
  | .ca30159 => interpretationOf library tobaccoLicenseCode tobaccoLicensePlan
      .tobaccoLicense .tobaccoLicense tobaccoLicense_every_paragraph (.ca30159 (tobaccoOfficeExample "30159"))
  | .ca32101 => interpretationOf library alcoholTaxPermitsCode alcoholTaxPermitsPlan
      .alcoholTaxPermits .alcoholTaxPermits alcoholTaxPermits_every_paragraph (.ca32101 (alcoholRegistrationExample "32101"))
  | .ca32109 => interpretationOf library alcoholTaxPermitsCode alcoholTaxPermitsPlan
      .alcoholTaxPermits .alcoholTaxPermits alcoholTaxPermits_every_paragraph (.ca32109 (alcoholRegistrationExample "32109"))
  | .ca32110 => interpretationOf library alcoholTaxPermitsCode alcoholTaxPermitsPlan
      .alcoholTaxPermits .alcoholTaxPermits alcoholTaxPermits_every_paragraph (.ca32110 (alcoholRegistrationExample "32110"))
  | .ca32111 => interpretationOf library alcoholTaxPermitsCode alcoholTaxPermitsPlan
      .alcoholTaxPermits .alcoholTaxPermits alcoholTaxPermits_every_paragraph (.ca32111 (alcoholRegistrationExample "32111"))
  | .ca30242 => interpretationOf library urgentCollectionAssessmentCode urgentCollectionAssessmentPlan
      .urgentCollectionAssessment .urgentCollectionAssessment urgentCollectionAssessment_every_paragraph (.ca30242 (urgentDebtExample "30201" "30241"))
  | .ca30241 => interpretationOf library urgentCollectionAssessmentCode urgentCollectionAssessmentPlan
      .urgentCollectionAssessment .urgentCollectionAssessment urgentCollectionAssessment_every_paragraph (.ca30241 (urgentDebtExample "30201" "30241"))
  | .ca32311 => interpretationOf library urgentCollectionAssessmentCode urgentCollectionAssessmentPlan
      .urgentCollectionAssessment .urgentCollectionAssessment urgentCollectionAssessment_every_paragraph (.ca32311 (urgentDebtExample "32271" "32311"))
  | .ca38432 => interpretationOf library urgentCollectionAssessmentCode urgentCollectionAssessmentPlan
      .urgentCollectionAssessment .urgentCollectionAssessment urgentCollectionAssessment_every_paragraph (.ca38432 (urgentDebtExample "38411" "38431"))
  | .ca38431 => interpretationOf library urgentCollectionAssessmentCode urgentCollectionAssessmentPlan
      .urgentCollectionAssessment .urgentCollectionAssessment urgentCollectionAssessment_every_paragraph (.ca38431 (urgentDebtExample "38411" "38431"))
  | .ca43350 => interpretationOf library urgentCollectionAssessmentCode urgentCollectionAssessmentPlan
      .urgentCollectionAssessment .urgentCollectionAssessment urgentCollectionAssessment_every_paragraph (.ca43350 (urgentDebtExample "43201" "43350"))
  | .ca45351 => interpretationOf library urgentCollectionAssessmentCode urgentCollectionAssessmentPlan
      .urgentCollectionAssessment .urgentCollectionAssessment urgentCollectionAssessment_every_paragraph (.ca45351 (urgentDebtExample "45201" "45351"))
  | .ca46301 => interpretationOf library urgentCollectionAssessmentCode urgentCollectionAssessmentPlan
      .urgentCollectionAssessment .urgentCollectionAssessment urgentCollectionAssessment_every_paragraph (.ca46301 (urgentDebtExample "46201" "46301"))
  | .ca50120x1 => interpretationOf library urgentCollectionAssessmentCode urgentCollectionAssessmentPlan
      .urgentCollectionAssessment .urgentCollectionAssessment urgentCollectionAssessment_every_paragraph (.ca50120x1 (urgentDebtExample "50113" "50120.1"))
  | .ca55101 => interpretationOf library urgentCollectionAssessmentCode urgentCollectionAssessmentPlan
      .urgentCollectionAssessment .urgentCollectionAssessment urgentCollectionAssessment_every_paragraph (.ca55101 (urgentDebtExample "55061" "55101"))
  | .ca60331 => interpretationOf library urgentCollectionAssessmentCode urgentCollectionAssessmentPlan
      .urgentCollectionAssessment .urgentCollectionAssessment urgentCollectionAssessment_every_paragraph (.ca60331 (urgentDebtExample "60310" "60330"))
  | .ca60330 => interpretationOf library urgentCollectionAssessmentCode urgentCollectionAssessmentPlan
      .urgentCollectionAssessment .urgentCollectionAssessment urgentCollectionAssessment_every_paragraph (.ca60330 (urgentDebtExample "60310" "60330"))
  | .ca7699 => interpretationOf library urgentCollectionAssessmentCode urgentCollectionAssessmentPlan
      .urgentCollectionAssessment .urgentCollectionAssessment urgentCollectionAssessment_every_paragraph (.ca7699 (urgentDebtExample "7670" "7698"))
  | .ca7698 => interpretationOf library urgentCollectionAssessmentCode urgentCollectionAssessmentPlan
      .urgentCollectionAssessment .urgentCollectionAssessment urgentCollectionAssessment_every_paragraph (.ca7698 (urgentDebtExample "7670" "7698"))
  | .ca8827 => interpretationOf library urgentCollectionAssessmentCode urgentCollectionAssessmentPlan
      .urgentCollectionAssessment .urgentCollectionAssessment urgentCollectionAssessment_every_paragraph (.ca8827 (urgentDebtExample "8776" "8826"))
  | .ca8826 => interpretationOf library urgentCollectionAssessmentCode urgentCollectionAssessmentPlan
      .urgentCollectionAssessment .urgentCollectionAssessment urgentCollectionAssessment_every_paragraph (.ca8826 (urgentDebtExample "8776" "8826"))
  | .ca6537 => interpretationOf library urgentCollectionAssessmentCode urgentCollectionAssessmentPlan
      .urgentCollectionAssessment .urgentCollectionAssessment urgentCollectionAssessment_every_paragraph (.ca6537 (urgentDebtExample "6481" "6536"))
  | .ca6536 => interpretationOf library urgentCollectionAssessmentCode urgentCollectionAssessmentPlan
      .urgentCollectionAssessment .urgentCollectionAssessment urgentCollectionAssessment_every_paragraph (.ca6536 (urgentDebtExample "6481" "6536"))
  | .ca30174 => interpretationOf library urgentCollectionAssessmentCode urgentCollectionAssessmentPlan
      .urgentCollectionAssessment .urgentCollectionAssessment urgentCollectionAssessment_every_paragraph (.ca30174 (urgentDebtExample "30201" "30173"))
  | .ca30243 => interpretationOf library urgentPetitionCode urgentPetitionPlan
      .urgentPetition .urgentPetition urgentPetition_every_paragraph (.ca30243 (contestExample "30201" "30241"))
  | .ca32312 => interpretationOf library urgentPetitionCode urgentPetitionPlan
      .urgentPetition .urgentPetition urgentPetition_every_paragraph (.ca32312 (contestExample "32271" "32311"))
  | .ca38433 => interpretationOf library urgentPetitionCode urgentPetitionPlan
      .urgentPetition .urgentPetition urgentPetition_every_paragraph (.ca38433 (contestExample "38411" "38431"))
  | .ca43351 => interpretationOf library urgentPetitionCode urgentPetitionPlan
      .urgentPetition .urgentPetition urgentPetition_every_paragraph (.ca43351 (contestExample "43201" "43350"))
  | .ca45352 => interpretationOf library urgentPetitionCode urgentPetitionPlan
      .urgentPetition .urgentPetition urgentPetition_every_paragraph (.ca45352 (contestExample "45201" "45351"))
  | .ca46302 => interpretationOf library urgentPetitionCode urgentPetitionPlan
      .urgentPetition .urgentPetition urgentPetition_every_paragraph (.ca46302 (contestExample "46201" "46301"))
  | .ca50120x2 => interpretationOf library urgentPetitionCode urgentPetitionPlan
      .urgentPetition .urgentPetition urgentPetition_every_paragraph (.ca50120x2 (contestExample "50113" "50120.1"))
  | .ca55102 => interpretationOf library urgentPetitionCode urgentPetitionPlan
      .urgentPetition .urgentPetition urgentPetition_every_paragraph (.ca55102 (contestExample "55061" "55101"))
  | .ca60332 => interpretationOf library urgentPetitionCode urgentPetitionPlan
      .urgentPetition .urgentPetition urgentPetition_every_paragraph (.ca60332 (contestExample "60310" "60330"))
  | .ca7700 => interpretationOf library urgentPetitionCode urgentPetitionPlan
      .urgentPetition .urgentPetition urgentPetition_every_paragraph (.ca7700 (contestExample "7670" "7698"))
  | .ca8828 => interpretationOf library urgentPetitionCode urgentPetitionPlan
      .urgentPetition .urgentPetition urgentPetition_every_paragraph (.ca8828 (contestExample "8776" "8826"))
  | .ca6538 => interpretationOf library urgentPetitionCode urgentPetitionPlan
      .urgentPetition .urgentPetition urgentPetition_every_paragraph (.ca6538 (contestExample "6481" "6536"))
  | .ca30175 => interpretationOf library urgentPetitionCode urgentPetitionPlan
      .urgentPetition .urgentPetition urgentPetition_every_paragraph (.ca30175 (contestExample "30201" "30173"))

def catalog : List Code := [
  .ca6470, .ca6471, .ca6471x4, .ca6471x6, .ca6472,
  .ca6473, .ca6474, .ca6476, .ca6477, .ca6478,
  .ca6479, .ca7659, .ca7659x1, .ca7659x2, .ca7659x3,
  .ca7659x4, .ca7659x5, .ca7659x6, .ca7659x7, .ca7659x8,
  .ca30190, .ca32260, .ca40067, .ca41060, .ca43170,
  .ca45160, .ca46160, .ca50112x7, .ca55050, .ca60250,
  .ca7659x9, .ca8760, .ca6479x3, .ca6479x31, .ca6479x4,
  .ca6479x5, .ca6701, .ca38501, .ca8951, .ca43102,
  .ca45102, .ca46401, .ca50108x2, .ca55022, .ca6480x7,
  .ca32102, .ca60401, .ca7486, .ca32103, .ca6815,
  .ca38565, .ca8956, .ca7487, .ca60406, .ca30142,
  .ca30143, .ca32104, .ca30146, .ca32106, .ca30144,
  .ca32107, .ca30140, .ca30140x1, .ca30141, .ca30147,
  .ca30148, .ca30149, .ca30151, .ca30155, .ca30156,
  .ca30157, .ca30158, .ca30159, .ca32101, .ca32109,
  .ca32110, .ca32111, .ca30242, .ca30241, .ca32311,
  .ca38432, .ca38431, .ca43350, .ca45351, .ca46301,
  .ca50120x1, .ca55101, .ca60331, .ca60330, .ca7699,
  .ca7698, .ca8827, .ca8826, .ca6537, .ca6536,
  .ca30174, .ca30243, .ca32312, .ca38433, .ca43351,
  .ca45352, .ca46302, .ca50120x2, .ca55102, .ca60332,
  .ca7700, .ca8828, .ca6538, .ca30175]
end TaxLaw.StateProcedureDealerAndFuelAdvancesLaw
