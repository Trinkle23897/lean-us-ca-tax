import TaxLaw.SectionDecisionsEnactTaxableYearRules
namespace TaxLaw.SectionDecisionsEnactTaxableYearLaw
open Lean
open TaxLaw.SectionDecisionsLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def enactTaxableYearCode : EnactTaxableYearInput → Code
  | .readCA_19506 .. => .readCA_19506
  | .readCA_19520 .. => .readCA_19520
  | .readCA_19526 .. => .readCA_19526
  | .readCA_19529 .. => .readCA_19529
  | .readCA_19581 .. => .readCA_19581
  | .readCA_19602 .. => .readCA_19602
  | .readCA_19605 .. => .readCA_19605
  | .readCA_19607 .. => .readCA_19607

theorem enactTaxableYear_every_paragraph (x : EnactTaxableYearInput) :
    coveredRows (enactTaxableYearPlan x) (enactTaxableYearCode x).words ∧
    consequence ⟨enactTaxableYearCode x,some true,.enactTaxableYear x⟩ = .effect (.enactTaxableYear (decidePlan (enactTaxableYearPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactTelephoneCode : EnactTelephoneInput → Code
  | .readCA_41001 .. => .readCA_41001
  | .readCA_41004 .. => .readCA_41004
  | .readCA_41040 .. => .readCA_41040
  | .readCA_41143_4 .. => .readCA_41143_4
  | .readCA_41143 .. => .readCA_41143
  | .readCA_41144 .. => .readCA_41144
  | .readCA_42107 .. => .readCA_42107

theorem enactTelephone_every_paragraph (x : EnactTelephoneInput) :
    coveredRows (enactTelephonePlan x) (enactTelephoneCode x).words ∧
    consequence ⟨enactTelephoneCode x,some true,.enactTelephone x⟩ = .effect (.enactTelephone (decidePlan (enactTelephonePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactTitleCode : EnactTitleInput → Code
  | .readCA_481 .. => .readCA_481
  | .readCA_485 .. => .readCA_485
  | .readCA_62_11 .. => .readCA_62_11
  | .readCA_67 .. => .readCA_67

theorem enactTitle_every_paragraph (x : EnactTitleInput) :
    coveredRows (enactTitlePlan x) (enactTitleCode x).words ∧
    consequence ⟨enactTitleCode x,some true,.enactTitle x⟩ = .effect (.enactTitle (decidePlan (enactTitlePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactTobaccoLawCode : EnactTobaccoLawInput → Code
  | .readUS_5721 .. => .readUS_5721
  | .readUS_5722 .. => .readUS_5722
  | .readUS_5741 .. => .readUS_5741

theorem enactTobaccoLaw_every_paragraph (x : EnactTobaccoLawInput) :
    coveredRows (enactTobaccoLawPlan x) (enactTobaccoLawCode x).words ∧
    consequence ⟨enactTobaccoLawCode x,some true,.enactTobaccoLaw x⟩ = .effect (.enactTobaccoLaw (decidePlan (enactTobaccoLawPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactTraderRightsCode : EnactTraderRightsInput → Code
  | .readUS_7524 .. => .readUS_7524
  | .readCA_19730 .. => .readCA_19730
  | .readCA_7070 .. => .readCA_7070
  | .readCA_7080 .. => .readCA_7080
  | .readCA_7153_5 .. => .readCA_7153_5

theorem enactTraderRights_every_paragraph (x : EnactTraderRightsInput) :
    coveredRows (enactTraderRightsPlan x) (enactTraderRightsCode x).words ∧
    consequence ⟨enactTraderRightsCode x,some true,.enactTraderRights x⟩ = .effect (.enactTraderRights (decidePlan (enactTraderRightsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactTransportCode : EnactTransportInput → Code
  | .readCA_6272 .. => .readCA_6272
  | .readCA_6281 .. => .readCA_6281

theorem enactTransport_every_paragraph (x : EnactTransportInput) :
    coveredRows (enactTransportPlan x) (enactTransportCode x).words ∧
    consequence ⟨enactTransportCode x,some true,.enactTransport x⟩ = .effect (.enactTransport (decidePlan (enactTransportPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactTrustIncomeCode : EnactTrustIncomeInput → Code
  | .readCA_17734 .. => .readCA_17734
  | .readCA_17745_1 .. => .readCA_17745_1
  | .readCA_17755 .. => .readCA_17755

theorem enactTrustIncome_every_paragraph (x : EnactTrustIncomeInput) :
    coveredRows (enactTrustIncomePlan x) (enactTrustIncomeCode x).words ∧
    consequence ⟨enactTrustIncomeCode x,some true,.enactTrustIncome x⟩ = .effect (.enactTrustIncome (decidePlan (enactTrustIncomePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactUnsecuredBooksCode : EnactUnsecuredBooksInput → Code
  | .readCA_3103 .. => .readCA_3103
  | .readCA_3104 .. => .readCA_3104

theorem enactUnsecuredBooks_every_paragraph (x : EnactUnsecuredBooksInput) :
    coveredRows (enactUnsecuredBooksPlan x) (enactUnsecuredBooksCode x).words ∧
    consequence ⟨enactUnsecuredBooksCode x,some true,.enactUnsecuredBooks x⟩ = .effect (.enactUnsecuredBooks (decidePlan (enactUnsecuredBooksPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactUtilitiesCode : EnactUtilitiesInput → Code
  | .readCA_38101 .. => .readCA_38101
  | .readCA_38105 .. => .readCA_38105
  | .readCA_38110 .. => .readCA_38110
  | .readCA_38115 .. => .readCA_38115
  | .readCA_38803 .. => .readCA_38803
  | .readCA_40001 .. => .readCA_40001
  | .readCA_40003 .. => .readCA_40003
  | .readCA_40005 .. => .readCA_40005
  | .readCA_40006 .. => .readCA_40006
  | .readCA_40018 .. => .readCA_40018
  | .readCA_40019_1 .. => .readCA_40019_1
  | .readCA_40019 .. => .readCA_40019
  | .readCA_40022 .. => .readCA_40022
  | .readCA_40024 .. => .readCA_40024
  | .readCA_40035 .. => .readCA_40035
  | .readCA_40041_5 .. => .readCA_40041_5
  | .readCA_40041 .. => .readCA_40041
  | .readCA_40043 .. => .readCA_40043
  | .readCA_40044 .. => .readCA_40044
  | .readCA_40181 .. => .readCA_40181
  | .readCA_40187 .. => .readCA_40187

theorem enactUtilities_every_paragraph (x : EnactUtilitiesInput) :
    coveredRows (enactUtilitiesPlan x) (enactUtilitiesCode x).words ∧
    consequence ⟨enactUtilitiesCode x,some true,.enactUtilities x⟩ = .effect (.enactUtilities (decidePlan (enactUtilitiesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactVehicleFlowCode : EnactVehicleFlowInput → Code
  | .readCA_6204 .. => .readCA_6204

theorem enactVehicleFlow_every_paragraph (x : EnactVehicleFlowInput) :
    coveredRows (enactVehicleFlowPlan x) (enactVehicleFlowCode x).words ∧
    consequence ⟨enactVehicleFlowCode x,some true,.enactVehicleFlow x⟩ = .effect (.enactVehicleFlow (decidePlan (enactVehicleFlowPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactWeatherCode : EnactWeatherInput → Code
  | .readCA_182_5 .. => .readCA_182_5
  | .readCA_184 .. => .readCA_184
  | .readCA_187_5 .. => .readCA_187_5
  | .readCA_187 .. => .readCA_187
  | .readCA_188_5 .. => .readCA_188_5
  | .readCA_188 .. => .readCA_188
  | .readCA_190 .. => .readCA_190
  | .readCA_191 .. => .readCA_191
  | .readCA_196_93_RTC196_93_199533 .. => .readCA_196_93_RTC196_93_199533
  | .readCA_196_93_RTC196_93_199543 .. => .readCA_196_93_RTC196_93_199543
  | .readCA_196_93_RTC196_93_199553 .. => .readCA_196_93_RTC196_93_199553
  | .readCA_197_2 .. => .readCA_197_2
  | .readCA_197_3 .. => .readCA_197_3
  | .readCA_197_4 .. => .readCA_197_4
  | .readCA_197_5 .. => .readCA_197_5
  | .readCA_197_6 .. => .readCA_197_6
  | .readCA_197_8 .. => .readCA_197_8
  | .readCA_197_9 .. => .readCA_197_9
  | .readCA_198 .. => .readCA_198

theorem enactWeather_every_paragraph (x : EnactWeatherInput) :
    coveredRows (enactWeatherPlan x) (enactWeatherCode x).words ∧
    consequence ⟨enactWeatherCode x,some true,.enactWeather x⟩ = .effect (.enactWeather (decidePlan (enactWeatherPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactWelfareLandCode : EnactWelfareLandInput → Code
  | .readCA_214_10 .. => .readCA_214_10

theorem enactWelfareLand_every_paragraph (x : EnactWelfareLandInput) :
    coveredRows (enactWelfareLandPlan x) (enactWelfareLandCode x).words ∧
    consequence ⟨enactWelfareLandCode x,some true,.enactWelfareLand x⟩ = .effect (.enactWelfareLand (decidePlan (enactWelfareLandPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactWithheldCode : EnactWithheldInput → Code
  | .readUS_1444 .. => .readUS_1444
  | .readUS_1464 .. => .readUS_1464

theorem enactWithheld_every_paragraph (x : EnactWithheldInput) :
    coveredRows (enactWithheldPlan x) (enactWithheldCode x).words ∧
    consequence ⟨enactWithheldCode x,some true,.enactWithheld x⟩ = .effect (.enactWithheld (decidePlan (enactWithheldPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .readCA_19506 => interpretationOf library enactTaxableYearCode enactTaxableYearPlan
      .enactTaxableYear .enactTaxableYear enactTaxableYear_every_paragraph (.readCA_19506 (.unit))
  | .readCA_19520 => interpretationOf library enactTaxableYearCode enactTaxableYearPlan
      .enactTaxableYear .enactTaxableYear enactTaxableYear_every_paragraph ((let (x1,x2) : Bool × Bool := (true, false); .readCA_19520 x1 x2))
  | .readCA_19526 => interpretationOf library enactTaxableYearCode enactTaxableYearPlan
      .enactTaxableYear .enactTaxableYear enactTaxableYear_every_paragraph (.readCA_19526 (.unit))
  | .readCA_19529 => interpretationOf library enactTaxableYearCode enactTaxableYearPlan
      .enactTaxableYear .enactTaxableYear enactTaxableYear_every_paragraph ((let (x1,x2) : Bool × Bool := (true, true); .readCA_19529 x1 x2))
  | .readCA_19581 => interpretationOf library enactTaxableYearCode enactTaxableYearPlan
      .enactTaxableYear .enactTaxableYear enactTaxableYear_every_paragraph (.readCA_19581 (.unit))
  | .readCA_19602 => interpretationOf library enactTaxableYearCode enactTaxableYearPlan
      .enactTaxableYear .enactTaxableYear enactTaxableYear_every_paragraph (.readCA_19602 (.ordinaryPIT))
  | .readCA_19605 => interpretationOf library enactTaxableYearCode enactTaxableYearPlan
      .enactTaxableYear .enactTaxableYear enactTaxableYear_every_paragraph (.readCA_19605 (.fee19532))
  | .readCA_19607 => interpretationOf library enactTaxableYearCode enactTaxableYearPlan
      .enactTaxableYear .enactTaxableYear enactTaxableYear_every_paragraph (.readCA_19607 (.partnership17935))
  | .readCA_41001 => interpretationOf library enactTelephoneCode enactTelephonePlan
      .enactTelephone .enactTelephone enactTelephone_every_paragraph (.readCA_41001 (true))
  | .readCA_41004 => interpretationOf library enactTelephoneCode enactTelephonePlan
      .enactTelephone .enactTelephone enactTelephone_every_paragraph (.readCA_41004 (true))
  | .readCA_41040 => interpretationOf library enactTelephoneCode enactTelephonePlan
      .enactTelephone .enactTelephone enactTelephone_every_paragraph (.readCA_41040 (true))
  | .readCA_41143_4 => interpretationOf library enactTelephoneCode enactTelephonePlan
      .enactTelephone .enactTelephone enactTelephone_every_paragraph (.readCA_41143_4 ((true, (true, 125))))
  | .readCA_41143 => interpretationOf library enactTelephoneCode enactTelephonePlan
      .enactTelephone .enactTelephone enactTelephone_every_paragraph (.readCA_41143 (125))
  | .readCA_41144 => interpretationOf library enactTelephoneCode enactTelephonePlan
      .enactTelephone .enactTelephone enactTelephone_every_paragraph (.readCA_41144 ((true, true)))
  | .readCA_42107 => interpretationOf library enactTelephoneCode enactTelephonePlan
      .enactTelephone .enactTelephone enactTelephone_every_paragraph ((let (x1,x2) : Nat × List Nat := (125, (.cons 125 [])); .readCA_42107 x1 x2))
  | .readCA_481 => interpretationOf library enactTitleCode enactTitlePlan
      .enactTitle .enactTitle enactTitle_every_paragraph (.readCA_481 (true))
  | .readCA_485 => interpretationOf library enactTitleCode enactTitlePlan
      .enactTitle .enactTitle enactTitle_every_paragraph (.readCA_485 ((true, true)))
  | .readCA_62_11 => interpretationOf library enactTitleCode enactTitlePlan
      .enactTitle .enactTitle enactTitle_every_paragraph (.readCA_62_11 ((true, true)))
  | .readCA_67 => interpretationOf library enactTitleCode enactTitlePlan
      .enactTitle .enactTitle enactTitle_every_paragraph (.readCA_67 ((true, true)))
  | .readUS_5721 => interpretationOf library enactTobaccoLawCode enactTobaccoLawPlan
      .enactTobaccoLaw .enactTobaccoLaw enactTobaccoLaw_every_paragraph ((let (x1,x2,x3,x4) : TaxLaw.TobaccoLaw.Role × Bool × Bool × Bool := (.maker, (true, (true, true))); .readUS_5721 x1 x2 x3 x4))
  | .readUS_5722 => interpretationOf library enactTobaccoLawCode enactTobaccoLawPlan
      .enactTobaccoLaw .enactTobaccoLaw enactTobaccoLaw_every_paragraph ((let (x1,x2) : TaxLaw.TobaccoLaw.Role × Bool := (.maker, true); .readUS_5722 x1 x2))
  | .readUS_5741 => interpretationOf library enactTobaccoLawCode enactTobaccoLawPlan
      .enactTobaccoLaw .enactTobaccoLaw enactTobaccoLaw_every_paragraph ((let (x1,x2,x3) : TaxLaw.TobaccoLaw.Role × Bool × Bool := (.maker, (true, true)); .readUS_5741 x1 x2 x3))
  | .readUS_7524 => interpretationOf library enactTraderRightsCode enactTraderRightsPlan
      .enactTraderRights .enactTraderRights enactTraderRights_every_paragraph (.readUS_7524 (⟨⟨2025, 5, 15⟩, true, true, true, 125⟩))
  | .readCA_19730 => interpretationOf library enactTraderRightsCode enactTraderRightsPlan
      .enactTraderRights .enactTraderRights enactTraderRights_every_paragraph (.readCA_19730 (true))
  | .readCA_7070 => interpretationOf library enactTraderRightsCode enactTraderRightsPlan
      .enactTraderRights .enactTraderRights enactTraderRights_every_paragraph (.readCA_7070 (true))
  | .readCA_7080 => interpretationOf library enactTraderRightsCode enactTraderRightsPlan
      .enactTraderRights .enactTraderRights enactTraderRights_every_paragraph (.readCA_7080 (.unit))
  | .readCA_7153_5 => interpretationOf library enactTraderRightsCode enactTraderRightsPlan
      .enactTraderRights .enactTraderRights enactTraderRights_every_paragraph (.readCA_7153_5 ((true, (.cons 20250101 []))))
  | .readCA_6272 => interpretationOf library enactTransportCode enactTransportPlan
      .enactTransport .enactTransport enactTransport_every_paragraph (.readCA_6272 ((true, true)))
  | .readCA_6281 => interpretationOf library enactTransportCode enactTransportPlan
      .enactTransport .enactTransport enactTransport_every_paragraph (.readCA_6281 ((.home, ⟨true, true⟩)))
  | .readCA_17734 => interpretationOf library enactTrustIncomeCode enactTrustIncomePlan
      .enactTrustIncome .enactTrustIncome enactTrustIncome_every_paragraph (.readCA_17734 ((125, 125)))
  | .readCA_17745_1 => interpretationOf library enactTrustIncomeCode enactTrustIncomePlan
      .enactTrustIncome .enactTrustIncome enactTrustIncome_every_paragraph (.readCA_17745_1 (125))
  | .readCA_17755 => interpretationOf library enactTrustIncomeCode enactTrustIncomePlan
      .enactTrustIncome .enactTrustIncome enactTrustIncome_every_paragraph (.readCA_17755 ((20250101, ⟨(.netIncome true), 20250101, 20250101, 500, none, 20250101, 20250101, 20250101, 20250101, 20250101, 20250101, 20250101, 20250101, 20250101, true⟩)))
  | .readCA_3103 => interpretationOf library enactUnsecuredBooksCode enactUnsecuredBooksPlan
      .enactUnsecuredBooks .enactUnsecuredBooks enactUnsecuredBooks_every_paragraph (.readCA_3103 ({ recorded := { year := 2012, month := 5, day := 3 }, reRecorded := [{ year := 2022, month := 4, day := 30 }], asOf := { year := 2025, month := 3, day := 9 }, releasedOrOtherwiseDischarged := false, formerTaxCanceled := false, paidFully := false, recordedSatisfaction := false, ordinaryFee := 17, propertyInCountyDuringLien := true, personalProperty := true, valuePurchaserWithoutActualKnowledge := true, ordinaryUnstayedPeriodConfirmed := true }))
  | .readCA_3104 => interpretationOf library enactUnsecuredBooksCode enactUnsecuredBooksPlan
      .enactUnsecuredBooks .enactUnsecuredBooks enactUnsecuredBooks_every_paragraph ((let (x1,x2) : Nat × Nat := (125, 125); .readCA_3104 x1 x2))
  | .readCA_38101 => interpretationOf library enactUtilitiesCode enactUtilitiesPlan
      .enactUtilities .enactUtilities enactUtilities_every_paragraph (.readCA_38101 (true))
  | .readCA_38105 => interpretationOf library enactUtilitiesCode enactUtilitiesPlan
      .enactUtilities .enactUtilities enactUtilities_every_paragraph (.readCA_38105 ("sample"))
  | .readCA_38110 => interpretationOf library enactUtilitiesCode enactUtilitiesPlan
      .enactUtilities .enactUtilities enactUtilities_every_paragraph (.readCA_38110 (⟨⟨2025, 5, 15⟩, ⟨true, false, true, true, true⟩, true, true, false, true, (.cons (125, 125) []), true⟩))
  | .readCA_38115 => interpretationOf library enactUtilitiesCode enactUtilitiesPlan
      .enactUtilities .enactUtilities enactUtilities_every_paragraph (.readCA_38115 (⟨⟨2025, 5, 15⟩, ⟨true, false, true, true, true⟩, true, true, false, true, (.cons (125, 125) []), true⟩))
  | .readCA_38803 => interpretationOf library enactUtilitiesCode enactUtilitiesPlan
      .enactUtilities .enactUtilities enactUtilities_every_paragraph (.readCA_38803 (true))
  | .readCA_40001 => interpretationOf library enactUtilitiesCode enactUtilitiesPlan
      .enactUtilities .enactUtilities enactUtilities_every_paragraph (.readCA_40001 (true))
  | .readCA_40003 => interpretationOf library enactUtilitiesCode enactUtilitiesPlan
      .enactUtilities .enactUtilities enactUtilities_every_paragraph (.readCA_40003 (true))
  | .readCA_40005 => interpretationOf library enactUtilitiesCode enactUtilitiesPlan
      .enactUtilities .enactUtilities enactUtilities_every_paragraph (.readCA_40005 (true))
  | .readCA_40006 => interpretationOf library enactUtilitiesCode enactUtilitiesPlan
      .enactUtilities .enactUtilities enactUtilities_every_paragraph (.readCA_40006 (true))
  | .readCA_40018 => interpretationOf library enactUtilitiesCode enactUtilitiesPlan
      .enactUtilities .enactUtilities enactUtilities_every_paragraph (.readCA_40018 ({ periodBegins := { year := 2025, month := 5, day := 1 }, purchaseFromUtilityOrUnitedStates := true, utilitySaleHere := true, actuallyConsumedHere := none, consumerIsUtility := false, utilityAgreedCollection := false, meteredKwh := 100000, establishedCorrection := none, resaleOrProcessKwh := 0, pooledKwhCertifiedDeduction := 0, producedDuringQuarter := 0, constitutional := TaxLaw.Utilities.Ruling.pending { year := 2025, month := 6, day := 2 }, paidStateOrRegisteredUtility := false, classificationsAndMeterVerified := true }))
  | .readCA_40019_1 => interpretationOf library enactUtilitiesCode enactUtilitiesPlan
      .enactUtilities .enactUtilities enactUtilities_every_paragraph (.readCA_40019_1 ({ periodBegins := { year := 2025, month := 5, day := 1 }, purchaseFromUtilityOrUnitedStates := true, utilitySaleHere := true, actuallyConsumedHere := none, consumerIsUtility := false, utilityAgreedCollection := false, meteredKwh := 100000, establishedCorrection := none, resaleOrProcessKwh := 0, pooledKwhCertifiedDeduction := 0, producedDuringQuarter := 0, constitutional := TaxLaw.Utilities.Ruling.pending { year := 2025, month := 6, day := 2 }, paidStateOrRegisteredUtility := false, classificationsAndMeterVerified := true }))
  | .readCA_40019 => interpretationOf library enactUtilitiesCode enactUtilitiesPlan
      .enactUtilities .enactUtilities enactUtilities_every_paragraph (.readCA_40019 ({ periodBegins := { year := 2025, month := 5, day := 1 }, purchaseFromUtilityOrUnitedStates := true, utilitySaleHere := true, actuallyConsumedHere := none, consumerIsUtility := false, utilityAgreedCollection := false, meteredKwh := 100000, establishedCorrection := none, resaleOrProcessKwh := 0, pooledKwhCertifiedDeduction := 0, producedDuringQuarter := 0, constitutional := TaxLaw.Utilities.Ruling.pending { year := 2025, month := 6, day := 2 }, paidStateOrRegisteredUtility := false, classificationsAndMeterVerified := true }))
  | .readCA_40022 => interpretationOf library enactUtilitiesCode enactUtilitiesPlan
      .enactUtilities .enactUtilities enactUtilities_every_paragraph ((let (x1,x2,x3) : Nat × Nat × Nat := (125, (125, 125)); .readCA_40022 x1 x2 x3))
  | .readCA_40024 => interpretationOf library enactUtilitiesCode enactUtilitiesPlan
      .enactUtilities .enactUtilities enactUtilities_every_paragraph (.readCA_40024 (true))
  | .readCA_40035 => interpretationOf library enactUtilitiesCode enactUtilitiesPlan
      .enactUtilities .enactUtilities enactUtilities_every_paragraph (.readCA_40035 (true))
  | .readCA_40041_5 => interpretationOf library enactUtilitiesCode enactUtilitiesPlan
      .enactUtilities .enactUtilities enactUtilities_every_paragraph (.readCA_40041_5 ({ periodBegins := { year := 2025, month := 5, day := 1 }, purchaseFromUtilityOrUnitedStates := true, utilitySaleHere := true, actuallyConsumedHere := none, consumerIsUtility := false, utilityAgreedCollection := false, meteredKwh := 100000, establishedCorrection := none, resaleOrProcessKwh := 0, pooledKwhCertifiedDeduction := 0, producedDuringQuarter := 0, constitutional := TaxLaw.Utilities.Ruling.pending { year := 2025, month := 6, day := 2 }, paidStateOrRegisteredUtility := false, classificationsAndMeterVerified := true }))
  | .readCA_40041 => interpretationOf library enactUtilitiesCode enactUtilitiesPlan
      .enactUtilities .enactUtilities enactUtilities_every_paragraph (.readCA_40041 ({ periodBegins := { year := 2025, month := 5, day := 1 }, purchaseFromUtilityOrUnitedStates := true, utilitySaleHere := true, actuallyConsumedHere := none, consumerIsUtility := false, utilityAgreedCollection := false, meteredKwh := 100000, establishedCorrection := none, resaleOrProcessKwh := 0, pooledKwhCertifiedDeduction := 0, producedDuringQuarter := 0, constitutional := TaxLaw.Utilities.Ruling.pending { year := 2025, month := 6, day := 2 }, paidStateOrRegisteredUtility := false, classificationsAndMeterVerified := true }))
  | .readCA_40043 => interpretationOf library enactUtilitiesCode enactUtilitiesPlan
      .enactUtilities .enactUtilities enactUtilities_every_paragraph (.readCA_40043 ({ periodBegins := { year := 2025, month := 5, day := 1 }, purchaseFromUtilityOrUnitedStates := true, utilitySaleHere := true, actuallyConsumedHere := none, consumerIsUtility := false, utilityAgreedCollection := false, meteredKwh := 100000, establishedCorrection := none, resaleOrProcessKwh := 0, pooledKwhCertifiedDeduction := 0, producedDuringQuarter := 0, constitutional := TaxLaw.Utilities.Ruling.pending { year := 2025, month := 6, day := 2 }, paidStateOrRegisteredUtility := false, classificationsAndMeterVerified := true }))
  | .readCA_40044 => interpretationOf library enactUtilitiesCode enactUtilitiesPlan
      .enactUtilities .enactUtilities enactUtilities_every_paragraph (.readCA_40044 ({ periodBegins := { year := 2025, month := 5, day := 1 }, purchaseFromUtilityOrUnitedStates := true, utilitySaleHere := true, actuallyConsumedHere := none, consumerIsUtility := false, utilityAgreedCollection := false, meteredKwh := 100000, establishedCorrection := none, resaleOrProcessKwh := 0, pooledKwhCertifiedDeduction := 0, producedDuringQuarter := 0, constitutional := TaxLaw.Utilities.Ruling.pending { year := 2025, month := 6, day := 2 }, paidStateOrRegisteredUtility := false, classificationsAndMeterVerified := true }))
  | .readCA_40181 => interpretationOf library enactUtilitiesCode enactUtilitiesPlan
      .enactUtilities .enactUtilities enactUtilities_every_paragraph (.readCA_40181 (true))
  | .readCA_40187 => interpretationOf library enactUtilitiesCode enactUtilitiesPlan
      .enactUtilities .enactUtilities enactUtilities_every_paragraph (.readCA_40187 ((true, (true, 125))))
  | .readCA_6204 => interpretationOf library enactVehicleFlowCode enactVehicleFlowPlan
      .enactVehicleFlow .enactVehicleFlow enactVehicleFlow_every_paragraph (.readCA_6204 ((125, (125, 125))))
  | .readCA_182_5 => interpretationOf library enactWeatherCode enactWeatherPlan
      .enactWeather .enactWeather enactWeather_every_paragraph (.readCA_182_5 ((true, 125)))
  | .readCA_184 => interpretationOf library enactWeatherCode enactWeatherPlan
      .enactWeather .enactWeather enactWeather_every_paragraph (.readCA_184 ((true, 125)))
  | .readCA_187_5 => interpretationOf library enactWeatherCode enactWeatherPlan
      .enactWeather .enactWeather enactWeather_every_paragraph (.readCA_187_5 ((true, (125, 125))))
  | .readCA_187 => interpretationOf library enactWeatherCode enactWeatherPlan
      .enactWeather .enactWeather enactWeather_every_paragraph (.readCA_187 ((true, (125, 125))))
  | .readCA_188_5 => interpretationOf library enactWeatherCode enactWeatherPlan
      .enactWeather .enactWeather enactWeather_every_paragraph (.readCA_188_5 (.unit))
  | .readCA_188 => interpretationOf library enactWeatherCode enactWeatherPlan
      .enactWeather .enactWeather enactWeather_every_paragraph (.readCA_188 (.unit))
  | .readCA_190 => interpretationOf library enactWeatherCode enactWeatherPlan
      .enactWeather .enactWeather enactWeather_every_paragraph (.readCA_190 (.unit))
  | .readCA_191 => interpretationOf library enactWeatherCode enactWeatherPlan
      .enactWeather .enactWeather enactWeather_every_paragraph (.readCA_191 (⟨⟨.feb1986, true, true, true, 10000, 10000, ⟨1986, 4, 10⟩, true, true, ⟨1986, 4, 10⟩, true, none, none⟩, true, ⟨1986, 4, 10⟩, ⟨1986, 4, 10⟩⟩))
  | .readCA_196_93_RTC196_93_199533 => interpretationOf library enactWeatherCode enactWeatherPlan
      .enactWeather .enactWeather enactWeather_every_paragraph (.readCA_196_93_RTC196_93_199533 (⟨⟨"storm-related", ⟨1995, 1, 1⟩, "County", 1994, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨1995, 1, 2⟩), (.some ⟨1995, 1, 2⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .readCA_196_93_RTC196_93_199543 => interpretationOf library enactWeatherCode enactWeatherPlan
      .enactWeather .enactWeather enactWeather_every_paragraph (.readCA_196_93_RTC196_93_199543 (⟨⟨"storm-related", ⟨1995, 1, 1⟩, "County", 1994, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨1995, 1, 2⟩), (.some ⟨1995, 1, 2⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .readCA_196_93_RTC196_93_199553 => interpretationOf library enactWeatherCode enactWeatherPlan
      .enactWeather .enactWeather enactWeather_every_paragraph (.readCA_196_93_RTC196_93_199553 (⟨⟨"storm-related", ⟨1995, 1, 1⟩, "County", 1994, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨1995, 1, 2⟩), (.some ⟨1995, 1, 2⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .readCA_197_2 => interpretationOf library enactWeatherCode enactWeatherPlan
      .enactWeather .enactWeather enactWeather_every_paragraph (.readCA_197_2 ((true, 125)))
  | .readCA_197_3 => interpretationOf library enactWeatherCode enactWeatherPlan
      .enactWeather .enactWeather enactWeather_every_paragraph (.readCA_197_3 ((true, 125)))
  | .readCA_197_4 => interpretationOf library enactWeatherCode enactWeatherPlan
      .enactWeather .enactWeather enactWeather_every_paragraph (.readCA_197_4 ((true, 125)))
  | .readCA_197_5 => interpretationOf library enactWeatherCode enactWeatherPlan
      .enactWeather .enactWeather enactWeather_every_paragraph (.readCA_197_5 ((true, (125, 125))))
  | .readCA_197_6 => interpretationOf library enactWeatherCode enactWeatherPlan
      .enactWeather .enactWeather enactWeather_every_paragraph (.readCA_197_6 ((true, (125, 125))))
  | .readCA_197_8 => interpretationOf library enactWeatherCode enactWeatherPlan
      .enactWeather .enactWeather enactWeather_every_paragraph (.readCA_197_8 (.unit))
  | .readCA_197_9 => interpretationOf library enactWeatherCode enactWeatherPlan
      .enactWeather .enactWeather enactWeather_every_paragraph (.readCA_197_9 (⟨⟨.quake1989, true, true, true, 3, 3, ⟨1989, 6, 30⟩, true, true, ⟨1989, 6, 30⟩, true, (.some ⟨1989, 6, 30⟩), (.some ⟨1989, 6, 30⟩)⟩, true, ⟨1989, 6, 30⟩, ⟨1989, 6, 30⟩⟩))
  | .readCA_198 => interpretationOf library enactWeatherCode enactWeatherPlan
      .enactWeather .enactWeather enactWeather_every_paragraph (.readCA_198 (.unit))
  | .readCA_214_10 => interpretationOf library enactWelfareLandCode enactWelfareLandPlan
      .enactWelfareLand .enactWelfareLand enactWelfareLand_every_paragraph (.readCA_214_10 (true))
  | .readUS_1444 => interpretationOf library enactWithheldCode enactWithheldPlan
      .enactWithheld .enactWithheld enactWithheld_every_paragraph (.readUS_1444 ((true, (125, 125))))
  | .readUS_1464 => interpretationOf library enactWithheldCode enactWithheldPlan
      .enactWithheld .enactWithheld enactWithheld_every_paragraph (.readUS_1464 ((125, true)))

def catalog : List Code := [
  .readCA_19506, .readCA_19520, .readCA_19526, .readCA_19529, .readCA_19581,
  .readCA_19602, .readCA_19605, .readCA_19607, .readCA_41001, .readCA_41004,
  .readCA_41040, .readCA_41143_4, .readCA_41143, .readCA_41144, .readCA_42107,
  .readCA_481, .readCA_485, .readCA_62_11, .readCA_67, .readUS_5721,
  .readUS_5722, .readUS_5741, .readUS_7524, .readCA_19730, .readCA_7070,
  .readCA_7080, .readCA_7153_5, .readCA_6272, .readCA_6281, .readCA_17734,
  .readCA_17745_1, .readCA_17755, .readCA_3103, .readCA_3104, .readCA_38101,
  .readCA_38105, .readCA_38110, .readCA_38115, .readCA_38803, .readCA_40001,
  .readCA_40003, .readCA_40005, .readCA_40006, .readCA_40018, .readCA_40019_1,
  .readCA_40019, .readCA_40022, .readCA_40024, .readCA_40035, .readCA_40041_5,
  .readCA_40041, .readCA_40043, .readCA_40044, .readCA_40181, .readCA_40187,
  .readCA_6204, .readCA_182_5, .readCA_184, .readCA_187_5, .readCA_187,
  .readCA_188_5, .readCA_188, .readCA_190, .readCA_191, .readCA_196_93_RTC196_93_199533,
  .readCA_196_93_RTC196_93_199543, .readCA_196_93_RTC196_93_199553, .readCA_197_2, .readCA_197_3, .readCA_197_4,
  .readCA_197_5, .readCA_197_6, .readCA_197_8, .readCA_197_9, .readCA_198,
  .readCA_214_10, .readUS_1444, .readUS_1464]
end TaxLaw.SectionDecisionsEnactTaxableYearLaw
