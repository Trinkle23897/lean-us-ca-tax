import TaxLaw.StateProcedureSanDiegoJusticeRules
namespace TaxLaw.StateProcedureSanDiegoJusticeLaw
open Lean
open TaxLaw.StateProcedureLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def sanDiegoJusticeCode : SanDiegoJusticeQuestion → Code
  | .ca7286x30 .. => .ca7286x30
  | .ca7286x31 .. => .ca7286x31
  | .ca7286x32 .. => .ca7286x32
  | .ca7286x33 .. => .ca7286x33
  | .ca7286x34 .. => .ca7286x34
  | .ca7286x35 .. => .ca7286x35
  | .ca7286x36 .. => .ca7286x36
  | .ca7286x37 .. => .ca7286x37
  | .ca7286x38 .. => .ca7286x38

theorem sanDiegoJustice_every_paragraph (x : SanDiegoJusticeQuestion) :
    coveredRows (sanDiegoJusticePlan x) (sanDiegoJusticeCode x).words ∧
    consequence ⟨sanDiegoJusticeCode x,some true,.sanDiegoJustice x⟩ = .effect (.sanDiegoJustice (decidePlan (sanDiegoJusticePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def regionalTransitAndMeasureHCode : RegionalTransitAndMeasureHQuestion → Code
  | .ca7286x40 .. => .ca7286x40
  | .ca7286x65 .. => .ca7286x65
  | .ca7290x5 .. => .ca7290x5

theorem regionalTransitAndMeasureH_every_paragraph (x : RegionalTransitAndMeasureHQuestion) :
    coveredRows (regionalTransitAndMeasureHPlan x) (regionalTransitAndMeasureHCode x).words ∧
    consequence ⟨regionalTransitAndMeasureHCode x,some true,.regionalTransitAndMeasureH x⟩ = .effect (.regionalTransitAndMeasureH (decidePlan (regionalTransitAndMeasureHPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def placeOfTaxableEventCode : PlaceOfTaxableEventQuestion → Code
  | .ca6010x5v19651960 .. => .ca6010x5v19651960
  | .ca6010x5v2026236 .. => .ca6010x5v2026236
  | .ca6010x5x1 .. => .ca6010x5x1
  | .ca6054 .. => .ca6054
  | .ca7202x1 .. => .ca7202x1
  | .ca7254 .. => .ca7254

theorem placeOfTaxableEvent_every_paragraph (x : PlaceOfTaxableEventQuestion) :
    coveredRows (placeOfTaxableEventPlan x) (placeOfTaxableEventCode x).words ∧
    consequence ⟨placeOfTaxableEventCode x,some true,.placeOfTaxableEvent x⟩ = .effect (.placeOfTaxableEvent (decidePlan (placeOfTaxableEventPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def directUsePaymentCode : DirectUsePaymentQuestion → Code
  | .ca7051x3v1998151 .. => .ca7051x3v1998151
  | .ca7051x3v20262319 .. => .ca7051x3v20262319
  | .ca6009x5 .. => .ca6009x5
  | .ca6052 .. => .ca6052
  | .ca6201x55 .. => .ca6201x55

theorem directUsePayment_every_paragraph (x : DirectUsePaymentQuestion) :
    coveredRows (directUsePaymentPlan x) (directUsePaymentCode x).words ∧
    consequence ⟨directUsePaymentCode x,some true,.directUsePayment x⟩ = .effect (.directUsePayment (decidePlan (directUsePaymentPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def assumedRetailLiabilityCode : AssumedRetailLiabilityQuestion → Code
  | .ca7051x1 .. => .ca7051x1
  | .ca7051x2 .. => .ca7051x2
  | .ca7051x5 .. => .ca7051x5

theorem assumedRetailLiability_every_paragraph (x : AssumedRetailLiabilityQuestion) :
    coveredRows (assumedRetailLiabilityPlan x) (assumedRetailLiabilityCode x).words ∧
    consequence ⟨assumedRetailLiabilityCode x,some true,.assumedRetailLiability x⟩ = .effect (.assumedRetailLiability (decidePlan (assumedRetailLiabilityPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def localSalesAndUseCode : LocalSalesAndUseQuestion → Code
  | .ca7205 .. => .ca7205
  | .ca7263 .. => .ca7263
  | .ca7261 .. => .ca7261
  | .ca7262 .. => .ca7262

theorem localSalesAndUse_every_paragraph (x : LocalSalesAndUseQuestion) :
    coveredRows (localSalesAndUsePlan x) (localSalesAndUseCode x).words ∧
    consequence ⟨localSalesAndUseCode x,some true,.localSalesAndUse x⟩ = .effect (.localSalesAndUse (decidePlan (localSalesAndUsePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def localAdministrativeRightsCode : LocalAdministrativeRightsQuestion → Code
  | .ca7200 .. => .ca7200
  | .ca7201 .. => .ca7201
  | .ca7207 .. => .ca7207
  | .ca7221 .. => .ca7221
  | .ca7222 .. => .ca7222
  | .ca7223 .. => .ca7223
  | .ca7224 .. => .ca7224
  | .ca7225 .. => .ca7225
  | .ca7226 .. => .ca7226
  | .ca7204 .. => .ca7204
  | .ca7209 .. => .ca7209
  | .ca7271 .. => .ca7271
  | .ca7269 .. => .ca7269

theorem localAdministrativeRights_every_paragraph (x : LocalAdministrativeRightsQuestion) :
    coveredRows (localAdministrativeRightsPlan x) (localAdministrativeRightsCode x).words ∧
    consequence ⟨localAdministrativeRightsCode x,some true,.localAdministrativeRights x⟩ = .effect (.localAdministrativeRights (decidePlan (localAdministrativeRightsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def localServiceCostsCode : LocalServiceCostsQuestion → Code
  | .ca7204x1 .. => .ca7204x1
  | .ca7212 .. => .ca7212
  | .ca7204x3 .. => .ca7204x3
  | .ca7271x1 .. => .ca7271x1
  | .ca7272 .. => .ca7272
  | .ca7273 .. => .ca7273
  | .ca7204x4 .. => .ca7204x4
  | .ca7273x2 .. => .ca7273x2
  | .ca7274 .. => .ca7274

theorem localServiceCosts_every_paragraph (x : LocalServiceCostsQuestion) :
    coveredRows (localServiceCostsPlan x) (localServiceCostsCode x).words ∧
    consequence ⟨localServiceCostsCode x,some true,.localServiceCosts x⟩ = .effect (.localServiceCosts (decidePlan (localServiceCostsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def countyAdministrationTermCode : CountyAdministrationTermQuestion → Code
  | .ca7203x5v19819515 .. => .ca7203x5v19819515
  | .ca7203x5v19969401 .. => .ca7203x5v19969401
  | .ca7210 .. => .ca7210
  | .ca7211 .. => .ca7211
  | .ca7282x3 .. => .ca7282x3

theorem countyAdministrationTerm_every_paragraph (x : CountyAdministrationTermQuestion) :
    coveredRows (countyAdministrationTermPlan x) (countyAdministrationTermCode x).words ∧
    consequence ⟨countyAdministrationTermCode x,some true,.countyAdministrationTerm x⟩ = .effect (.countyAdministrationTerm (decidePlan (countyAdministrationTermPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def districtTaxInvalidityCode : DistrictTaxInvalidityQuestion → Code
  | .ca7267 .. => .ca7267
  | .ca7275 .. => .ca7275
  | .ca7276 .. => .ca7276
  | .ca7277 .. => .ca7277
  | .ca7279 .. => .ca7279
  | .ca7279x5 .. => .ca7279x5
  | .ca7279x6 .. => .ca7279x6

theorem districtTaxInvalidity_every_paragraph (x : DistrictTaxInvalidityQuestion) :
    coveredRows (districtTaxInvalidityPlan x) (districtTaxInvalidityCode x).words ∧
    consequence ⟨districtTaxInvalidityCode x,some true,.districtTaxInvalidity x⟩ = .effect (.districtTaxInvalidity (decidePlan (districtTaxInvalidityPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def assessmentAndInformationCode : AssessmentAndInformationQuestion → Code
  | .ca19057 .. => .ca19057
  | .ca19058 .. => .ca19058
  | .ca19061 .. => .ca19061
  | .ca19064 .. => .ca19064
  | .ca19066x5 .. => .ca19066x5
  | .ca19087 .. => .ca19087

theorem assessmentAndInformation_every_paragraph (x : AssessmentAndInformationQuestion) :
    coveredRows (assessmentAndInformationPlan x) (assessmentAndInformationCode x).words ∧
    consequence ⟨assessmentAndInformationCode x,some true,.assessmentAndInformation x⟩ = .effect (.assessmentAndInformation (decidePlan (assessmentAndInformationPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def heldTaxDepositsCode : HeldTaxDepositsQuestion → Code
  | .ca19041x5 .. => .ca19041x5

theorem heldTaxDeposits_every_paragraph (x : HeldTaxDepositsQuestion) :
    coveredRows (heldTaxDepositsPlan x) (heldTaxDepositsCode x).words ∧
    consequence ⟨heldTaxDepositsCode x,some true,.heldTaxDeposits x⟩ = .effect (.heldTaxDeposits (decidePlan (heldTaxDepositsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def excessClaimedCreditsCode : ExcessClaimedCreditsQuestion → Code
  | .ca19052 .. => .ca19052
  | .ca19054 .. => .ca19054

theorem excessClaimedCredits_every_paragraph (x : ExcessClaimedCreditsQuestion) :
    coveredRows (excessClaimedCreditsPlan x) (excessClaimedCreditsCode x).words ∧
    consequence ⟨excessClaimedCreditsCode x,some true,.excessClaimedCredits x⟩ = .effect (.excessClaimedCredits (decidePlan (excessClaimedCreditsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def secondaryIncomeLiabilityCode : SecondaryIncomeLiabilityQuestion → Code
  | .ca19071 .. => .ca19071
  | .ca19072 .. => .ca19072
  | .ca19073 .. => .ca19073
  | .ca19074 .. => .ca19074

theorem secondaryIncomeLiability_every_paragraph (x : SecondaryIncomeLiabilityQuestion) :
    coveredRows (secondaryIncomeLiabilityPlan x) (secondaryIncomeLiabilityCode x).words ∧
    consequence ⟨secondaryIncomeLiabilityCode x,some true,.secondaryIncomeLiability x⟩ = .effect (.secondaryIncomeLiability (decidePlan (secondaryIncomeLiabilityPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def receivershipAndBankruptcyCode : ReceivershipAndBankruptcyQuestion → Code
  | .ca19088 .. => .ca19088
  | .ca19089 .. => .ca19089
  | .ca19090 .. => .ca19090
  | .ca19091 .. => .ca19091
  | .ca19092 .. => .ca19092

theorem receivershipAndBankruptcy_every_paragraph (x : ReceivershipAndBankruptcyQuestion) :
    coveredRows (receivershipAndBankruptcyPlan x) (receivershipAndBankruptcyCode x).words ∧
    consequence ⟨receivershipAndBankruptcyCode x,some true,.receivershipAndBankruptcy x⟩ = .effect (.receivershipAndBankruptcy (decidePlan (receivershipAndBankruptcyPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def cashJeopardyCode : CashJeopardyQuestion → Code
  | .ca19093 .. => .ca19093

theorem cashJeopardy_every_paragraph (x : CashJeopardyQuestion) :
    coveredRows (cashJeopardyPlan x) (cashJeopardyCode x).words ∧
    consequence ⟨cashJeopardyCode x,some true,.cashJeopardy x⟩ = .effect (.cashJeopardy (decidePlan (cashJeopardyPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def threatenedIncomeCollectionCode : ThreatenedIncomeCollectionQuestion → Code
  | .ca19081 .. => .ca19081
  | .ca19082 .. => .ca19082
  | .ca19083 .. => .ca19083
  | .ca19086 .. => .ca19086

theorem threatenedIncomeCollection_every_paragraph (x : ThreatenedIncomeCollectionQuestion) :
    coveredRows (threatenedIncomeCollectionPlan x) (threatenedIncomeCollectionCode x).words ∧
    consequence ⟨threatenedIncomeCollectionCode x,some true,.threatenedIncomeCollection x⟩ = .effect (.threatenedIncomeCollection (decidePlan (threatenedIncomeCollectionPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def expeditedIncomeReliefCode : ExpeditedIncomeReliefQuestion → Code
  | .ca19084 .. => .ca19084
  | .ca19085 .. => .ca19085

theorem expeditedIncomeRelief_every_paragraph (x : ExpeditedIncomeReliefQuestion) :
    coveredRows (expeditedIncomeReliefPlan x) (expeditedIncomeReliefCode x).words ∧
    consequence ⟨expeditedIncomeReliefCode x,some true,.expeditedIncomeRelief x⟩ = .effect (.expeditedIncomeRelief (decidePlan (expeditedIncomeReliefPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def eitcPublicInformationCode : EitcPublicInformationQuestion → Code
  | .ca19850 .. => .ca19850
  | .ca19851 .. => .ca19851
  | .ca19852 .. => .ca19852
  | .ca19853v20232771 .. => .ca19853v20232771
  | .ca19853v20232772 .. => .ca19853v20232772
  | .ca19854 .. => .ca19854
  | .ca19551x3 .. => .ca19551x3

theorem eitcPublicInformation_every_paragraph (x : EitcPublicInformationQuestion) :
    coveredRows (eitcPublicInformationPlan x) (eitcPublicInformationCode x).words ∧
    consequence ⟨eitcPublicInformationCode x,some true,.eitcPublicInformation x⟩ = .effect (.eitcPublicInformation (decidePlan (eitcPublicInformationPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def incomePaymentObligationsCode : IncomePaymentObligationsQuestion → Code
  | .ca19001 .. => .ca19001
  | .ca19009 .. => .ca19009
  | .ca19008 .. => .ca19008

theorem incomePaymentObligations_every_paragraph (x : IncomePaymentObligationsQuestion) :
    coveredRows (incomePaymentObligationsPlan x) (incomePaymentObligationsCode x).words ∧
    consequence ⟨incomePaymentObligationsCode x,some true,.incomePaymentObligations x⟩ = .effect (.incomePaymentObligations (decidePlan (incomePaymentObligationsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def jointIncomeTaxReliefCode : JointIncomeTaxReliefQuestion → Code
  | .ca19006 .. => .ca19006

theorem jointIncomeTaxRelief_every_paragraph (x : JointIncomeTaxReliefQuestion) :
    coveredRows (jointIncomeTaxReliefPlan x) (jointIncomeTaxReliefCode x).words ∧
    consequence ⟨jointIncomeTaxReliefCode x,some true,.jointIncomeTaxRelief x⟩ = .effect (.jointIncomeTaxRelief (decidePlan (jointIncomeTaxReliefPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def incomeInterestClockCode : IncomeInterestClockQuestion → Code
  | .ca19101 .. => .ca19101
  | .ca19109 .. => .ca19109
  | .ca19116 .. => .ca19116
  | .ca19117 .. => .ca19117

theorem incomeInterestClock_every_paragraph (x : IncomeInterestClockQuestion) :
    coveredRows (incomeInterestClockPlan x) (incomeInterestClockCode x).words ∧
    consequence ⟨incomeInterestClockCode x,some true,.incomeInterestClock x⟩ = .effect (.incomeInterestClock (decidePlan (incomeInterestClockPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def satisfactionByCreditCode : SatisfactionByCreditQuestion → Code
  | .ca19107 .. => .ca19107
  | .ca19108 .. => .ca19108
  | .ca19113 .. => .ca19113

theorem satisfactionByCredit_every_paragraph (x : SatisfactionByCreditQuestion) :
    coveredRows (satisfactionByCreditPlan x) (satisfactionByCreditCode x).words ∧
    consequence ⟨satisfactionByCreditCode x,some true,.satisfactionByCredit x⟩ = .effect (.satisfactionByCredit (decidePlan (satisfactionByCreditPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def taxYearCollectionCode : TaxYearCollectionQuestion → Code
  | .ca19114 .. => .ca19114
  | .ca19255 .. => .ca19255

theorem taxYearCollection_every_paragraph (x : TaxYearCollectionQuestion) :
    coveredRows (taxYearCollectionPlan x) (taxYearCollectionCode x).words ∧
    consequence ⟨taxYearCollectionCode x,some true,.taxYearCollection x⟩ = .effect (.taxYearCollection (decidePlan (taxYearCollectionPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def timelinessChargesCode : TimelinessChargesQuestion → Code
  | .ca19131 .. => .ca19131
  | .ca19132 .. => .ca19132
  | .ca19133 .. => .ca19133
  | .ca19135 .. => .ca19135

theorem timelinessCharges_every_paragraph (x : TimelinessChargesQuestion) :
    coveredRows (timelinessChargesPlan x) (timelinessChargesCode x).words ∧
    consequence ⟨timelinessChargesCode x,some true,.timelinessCharges x⟩ = .effect (.timelinessCharges (decidePlan (timelinessChargesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .ca7286x30 => interpretationOf library sanDiegoJusticeCode sanDiegoJusticePlan
      .sanDiegoJustice .sanDiegoJustice sanDiegoJustice_every_paragraph (.ca7286x30 justiceProject)
  | .ca7286x31 => interpretationOf library sanDiegoJusticeCode sanDiegoJusticePlan
      .sanDiegoJustice .sanDiegoJustice sanDiegoJustice_every_paragraph (.ca7286x31 justiceProject)
  | .ca7286x32 => interpretationOf library sanDiegoJusticeCode sanDiegoJusticePlan
      .sanDiegoJustice .sanDiegoJustice sanDiegoJustice_every_paragraph (.ca7286x32 justiceProject)
  | .ca7286x33 => interpretationOf library sanDiegoJusticeCode sanDiegoJusticePlan
      .sanDiegoJustice .sanDiegoJustice sanDiegoJustice_every_paragraph (.ca7286x33 justiceProject)
  | .ca7286x34 => interpretationOf library sanDiegoJusticeCode sanDiegoJusticePlan
      .sanDiegoJustice .sanDiegoJustice sanDiegoJustice_every_paragraph (.ca7286x34 justiceProject)
  | .ca7286x35 => interpretationOf library sanDiegoJusticeCode sanDiegoJusticePlan
      .sanDiegoJustice .sanDiegoJustice sanDiegoJustice_every_paragraph (.ca7286x35 justiceProject)
  | .ca7286x36 => interpretationOf library sanDiegoJusticeCode sanDiegoJusticePlan
      .sanDiegoJustice .sanDiegoJustice sanDiegoJustice_every_paragraph (.ca7286x36 justiceProject)
  | .ca7286x37 => interpretationOf library sanDiegoJusticeCode sanDiegoJusticePlan
      .sanDiegoJustice .sanDiegoJustice sanDiegoJustice_every_paragraph (.ca7286x37 justiceProject)
  | .ca7286x38 => interpretationOf library sanDiegoJusticeCode sanDiegoJusticePlan
      .sanDiegoJustice .sanDiegoJustice sanDiegoJustice_every_paragraph (.ca7286x38 justiceProject)
  | .ca7286x40 => interpretationOf library regionalTransitAndMeasureHCode regionalTransitAndMeasureHPlan
      .regionalTransitAndMeasureH .regionalTransitAndMeasureH regionalTransitAndMeasureH_every_paragraph (.ca7286x40 finalMeasureHDay)
  | .ca7286x65 => interpretationOf library regionalTransitAndMeasureHCode regionalTransitAndMeasureHPlan
      .regionalTransitAndMeasureH .regionalTransitAndMeasureH regionalTransitAndMeasureH_every_paragraph (.ca7286x65 caltrainMeasure)
  | .ca7290x5 => interpretationOf library regionalTransitAndMeasureHCode regionalTransitAndMeasureHPlan
      .regionalTransitAndMeasureH .regionalTransitAndMeasureH regionalTransitAndMeasureH_every_paragraph (.ca7290x5 solanoPair)
  | .ca6010x5v19651960 => interpretationOf library placeOfTaxableEventCode placeOfTaxableEventPlan
      .placeOfTaxableEvent .placeOfTaxableEvent placeOfTaxableEvent_every_paragraph (.ca6010x5v19651960 mediaDeliveryExample)
  | .ca6010x5v2026236 => interpretationOf library placeOfTaxableEventCode placeOfTaxableEventPlan
      .placeOfTaxableEvent .placeOfTaxableEvent placeOfTaxableEvent_every_paragraph (.ca6010x5v2026236 rankedDeliveryExample)
  | .ca6010x5x1 => interpretationOf library placeOfTaxableEventCode placeOfTaxableEventPlan
      .placeOfTaxableEvent .placeOfTaxableEvent placeOfTaxableEvent_every_paragraph (.ca6010x5x1 digitalDeliveryExample)
  | .ca6054 => interpretationOf library placeOfTaxableEventCode placeOfTaxableEventPlan
      .placeOfTaxableEvent .placeOfTaxableEvent placeOfTaxableEvent_every_paragraph (.ca6054 digitalDeliveryExample)
  | .ca7202x1 => interpretationOf library placeOfTaxableEventCode placeOfTaxableEventPlan
      .placeOfTaxableEvent .placeOfTaxableEvent placeOfTaxableEvent_every_paragraph (.ca7202x1 rankedDeliveryExample)
  | .ca7254 => interpretationOf library placeOfTaxableEventCode placeOfTaxableEventPlan
      .placeOfTaxableEvent .placeOfTaxableEvent placeOfTaxableEvent_every_paragraph (.ca7254 rankedDeliveryExample)
  | .ca7051x3v1998151 => interpretationOf library directUsePaymentCode directUsePaymentPlan
      .directUsePayment .directUsePayment directUsePayment_every_paragraph (.ca7051x3v1998151 agencyDirectExample)
  | .ca7051x3v20262319 => interpretationOf library directUsePaymentCode directUsePaymentPlan
      .directUsePayment .directUsePayment directUsePayment_every_paragraph (.ca7051x3v20262319 directDigitalExample)
  | .ca6009x5 => interpretationOf library directUsePaymentCode directUsePaymentPlan
      .directUsePayment .directUsePayment directUsePayment_every_paragraph (.ca6009x5 outsideDeployment)
  | .ca6052 => interpretationOf library directUsePaymentCode directUsePaymentPlan
      .directUsePayment .directUsePayment directUsePayment_every_paragraph (.ca6052 digitalPairExample)
  | .ca6201x55 => interpretationOf library directUsePaymentCode directUsePaymentPlan
      .directUsePayment .directUsePayment directUsePayment_every_paragraph (.ca6201x55 waiverExample)
  | .ca7051x1 => interpretationOf library assumedRetailLiabilityCode assumedRetailLiabilityPlan
      .assumedRetailLiability .assumedRetailLiability assumedRetailLiability_every_paragraph (.ca7051x1 substituteSalesExample)
  | .ca7051x2 => interpretationOf library assumedRetailLiabilityCode assumedRetailLiabilityPlan
      .assumedRetailLiability .assumedRetailLiability assumedRetailLiability_every_paragraph (.ca7051x2 substituteSalesExample)
  | .ca7051x5 => interpretationOf library assumedRetailLiabilityCode assumedRetailLiabilityPlan
      .assumedRetailLiability .assumedRetailLiability assumedRetailLiability_every_paragraph (.ca7051x5 ⟨true,true,true,true⟩)
  | .ca7205 => interpretationOf library localSalesAndUseCode localSalesAndUsePlan
      .localSalesAndUse .localSalesAndUse localSalesAndUse_every_paragraph (.ca7205 airportFuelExample)
  | .ca7263 => interpretationOf library localSalesAndUseCode localSalesAndUsePlan
      .localSalesAndUse .localSalesAndUse localSalesAndUse_every_paragraph (.ca7263 localWaiverExample)
  | .ca7261 => interpretationOf library localSalesAndUseCode localSalesAndUsePlan
      .localSalesAndUse .localSalesAndUse localSalesAndUse_every_paragraph (.ca7261 purchaseAtStore)
  | .ca7262 => interpretationOf library localSalesAndUseCode localSalesAndUsePlan
      .localSalesAndUse .localSalesAndUse localSalesAndUse_every_paragraph (.ca7262 laterDistrictBill)
  | .ca7200 => interpretationOf library localAdministrativeRightsCode localAdministrativeRightsPlan
      .localAdministrativeRights .localAdministrativeRights localAdministrativeRights_every_paragraph (.ca7200 supervisorsExample)
  | .ca7201 => interpretationOf library localAdministrativeRightsCode localAdministrativeRightsPlan
      .localAdministrativeRights .localAdministrativeRights localAdministrativeRights_every_paragraph (.ca7201 supervisorsExample)
  | .ca7207 => interpretationOf library localAdministrativeRightsCode localAdministrativeRightsPlan
      .localAdministrativeRights .localAdministrativeRights localAdministrativeRights_every_paragraph (.ca7207 supervisorsExample)
  | .ca7221 => interpretationOf library localAdministrativeRightsCode localAdministrativeRightsPlan
      .localAdministrativeRights .localAdministrativeRights localAdministrativeRights_every_paragraph (.ca7221 supervisorsExample)
  | .ca7222 => interpretationOf library localAdministrativeRightsCode localAdministrativeRightsPlan
      .localAdministrativeRights .localAdministrativeRights localAdministrativeRights_every_paragraph (.ca7222 supervisorsExample)
  | .ca7223 => interpretationOf library localAdministrativeRightsCode localAdministrativeRightsPlan
      .localAdministrativeRights .localAdministrativeRights localAdministrativeRights_every_paragraph (.ca7223 supervisorsExample)
  | .ca7224 => interpretationOf library localAdministrativeRightsCode localAdministrativeRightsPlan
      .localAdministrativeRights .localAdministrativeRights localAdministrativeRights_every_paragraph (.ca7224 supervisorsExample)
  | .ca7225 => interpretationOf library localAdministrativeRightsCode localAdministrativeRightsPlan
      .localAdministrativeRights .localAdministrativeRights localAdministrativeRights_every_paragraph (.ca7225 supervisorsExample)
  | .ca7226 => interpretationOf library localAdministrativeRightsCode localAdministrativeRightsPlan
      .localAdministrativeRights .localAdministrativeRights localAdministrativeRights_every_paragraph (.ca7226 supervisorsExample)
  | .ca7204 => interpretationOf library localAdministrativeRightsCode localAdministrativeRightsPlan
      .localAdministrativeRights .localAdministrativeRights localAdministrativeRights_every_paragraph (.ca7204 (regionalTransferExample false))
  | .ca7209 => interpretationOf library localAdministrativeRightsCode localAdministrativeRightsPlan
      .localAdministrativeRights .localAdministrativeRights localAdministrativeRights_every_paragraph (.ca7209 (regionalTransferExample false))
  | .ca7271 => interpretationOf library localAdministrativeRightsCode localAdministrativeRightsPlan
      .localAdministrativeRights .localAdministrativeRights localAdministrativeRights_every_paragraph (.ca7271 (regionalTransferExample true))
  | .ca7269 => interpretationOf library localAdministrativeRightsCode localAdministrativeRightsPlan
      .localAdministrativeRights .localAdministrativeRights localAdministrativeRights_every_paragraph (.ca7269 (regionalTransferExample true))
  | .ca7204x1 => interpretationOf library localServiceCostsCode localServiceCostsPlan
      .localServiceCosts .localServiceCosts localServiceCosts_every_paragraph (.ca7204x1 aerospaceCase)
  | .ca7212 => interpretationOf library localServiceCostsCode localServiceCostsPlan
      .localServiceCosts .localServiceCosts localServiceCosts_every_paragraph (.ca7212 (localPrepExample false))
  | .ca7204x3 => interpretationOf library localServiceCostsCode localServiceCostsPlan
      .localServiceCosts .localServiceCosts localServiceCosts_every_paragraph (.ca7204x3 (costShareExample false))
  | .ca7271x1 => interpretationOf library localServiceCostsCode localServiceCostsPlan
      .localServiceCosts .localServiceCosts localServiceCosts_every_paragraph (.ca7271x1 (offsetCase true))
  | .ca7272 => interpretationOf library localServiceCostsCode localServiceCostsPlan
      .localServiceCosts .localServiceCosts localServiceCosts_every_paragraph (.ca7272 (localPrepExample true))
  | .ca7273 => interpretationOf library localServiceCostsCode localServiceCostsPlan
      .localServiceCosts .localServiceCosts localServiceCosts_every_paragraph (.ca7273 (costShareExample true))
  | .ca7204x4 => interpretationOf library localServiceCostsCode localServiceCostsPlan
      .localServiceCosts .localServiceCosts localServiceCosts_every_paragraph (.ca7204x4 reportServicesExample)
  | .ca7273x2 => interpretationOf library localServiceCostsCode localServiceCostsPlan
      .localServiceCosts .localServiceCosts localServiceCosts_every_paragraph (.ca7273x2 reportServicesExample)
  | .ca7274 => interpretationOf library localServiceCostsCode localServiceCostsPlan
      .localServiceCosts .localServiceCosts localServiceCosts_every_paragraph (.ca7274 reportServicesExample)
  | .ca7203x5v19819515 => interpretationOf library countyAdministrationTermCode countyAdministrationTermPlan
      .countyAdministrationTerm .countyAdministrationTerm countyAdministrationTerm_every_paragraph (.ca7203x5v19819515 (administrationCase false))
  | .ca7203x5v19969401 => interpretationOf library countyAdministrationTermCode countyAdministrationTermPlan
      .countyAdministrationTerm .countyAdministrationTerm countyAdministrationTerm_every_paragraph (.ca7203x5v19969401 (administrationCase true))
  | .ca7210 => interpretationOf library countyAdministrationTermCode countyAdministrationTermPlan
      .countyAdministrationTerm .countyAdministrationTerm countyAdministrationTerm_every_paragraph (.ca7210 (additionalLevyExample true))
  | .ca7211 => interpretationOf library countyAdministrationTermCode countyAdministrationTermPlan
      .countyAdministrationTerm .countyAdministrationTerm countyAdministrationTerm_every_paragraph (.ca7211 (additionalLevyExample false))
  | .ca7282x3 => interpretationOf library countyAdministrationTermCode countyAdministrationTermPlan
      .countyAdministrationTerm .countyAdministrationTerm countyAdministrationTerm_every_paragraph (.ca7282x3 (administrationCase false))
  | .ca7267 => interpretationOf library districtTaxInvalidityCode districtTaxInvalidityPlan
      .districtTaxInvalidity .districtTaxInvalidity districtTaxInvalidity_every_paragraph (.ca7267 invalidCountyExample)
  | .ca7275 => interpretationOf library districtTaxInvalidityCode districtTaxInvalidityPlan
      .districtTaxInvalidity .districtTaxInvalidity districtTaxInvalidity_every_paragraph (.ca7275 reserveCase)
  | .ca7276 => interpretationOf library districtTaxInvalidityCode districtTaxInvalidityPlan
      .districtTaxInvalidity .districtTaxInvalidity districtTaxInvalidity_every_paragraph (.ca7276 rollbackExample)
  | .ca7277 => interpretationOf library districtTaxInvalidityCode districtTaxInvalidityPlan
      .districtTaxInvalidity .districtTaxInvalidity districtTaxInvalidity_every_paragraph (.ca7277 purchaseClaim)
  | .ca7279 => interpretationOf library districtTaxInvalidityCode districtTaxInvalidityPlan
      .districtTaxInvalidity .districtTaxInvalidity districtTaxInvalidity_every_paragraph (.ca7279 reserveCase)
  | .ca7279x5 => interpretationOf library districtTaxInvalidityCode districtTaxInvalidityPlan
      .districtTaxInvalidity .districtTaxInvalidity districtTaxInvalidity_every_paragraph (.ca7279x5 reviewRepayments)
  | .ca7279x6 => interpretationOf library districtTaxInvalidityCode districtTaxInvalidityPlan
      .districtTaxInvalidity .districtTaxInvalidity districtTaxInvalidity_every_paragraph (.ca7279x6 reviewRepayments)
  | .ca19057 => interpretationOf library assessmentAndInformationCode assessmentAndInformationPlan
      .assessmentAndInformation .assessmentAndInformation assessmentAndInformation_every_paragraph (.ca19057 {revisedNpa with facts := pausedNoticeExample})
  | .ca19058 => interpretationOf library assessmentAndInformationCode assessmentAndInformationPlan
      .assessmentAndInformation .assessmentAndInformation assessmentAndInformation_every_paragraph (.ca19058 revisedNpa)
  | .ca19061 => interpretationOf library assessmentAndInformationCode assessmentAndInformationPlan
      .assessmentAndInformation .assessmentAndInformation assessmentAndInformation_every_paragraph (.ca19061 conversionExample)
  | .ca19064 => interpretationOf library assessmentAndInformationCode assessmentAndInformationPlan
      .assessmentAndInformation .assessmentAndInformation assessmentAndInformation_every_paragraph (.ca19064 subpoenaExample)
  | .ca19066x5 => interpretationOf library assessmentAndInformationCode assessmentAndInformationPlan
      .assessmentAndInformation .assessmentAndInformation assessmentAndInformation_every_paragraph (.ca19066x5 foreignExample)
  | .ca19087 => interpretationOf library assessmentAndInformationCode assessmentAndInformationPlan
      .assessmentAndInformation .assessmentAndInformation assessmentAndInformation_every_paragraph (.ca19087 missing19087)
  | .ca19041x5 => interpretationOf library heldTaxDepositsCode heldTaxDepositsPlan
      .heldTaxDeposits .heldTaxDeposits heldTaxDeposits_every_paragraph (.ca19041x5 depositedWithFTB)
  | .ca19052 => interpretationOf library excessClaimedCreditsCode excessClaimedCreditsPlan
      .excessClaimedCredits .excessClaimedCredits excessClaimedCredits_every_paragraph (.ca19052 correctedCredit)
  | .ca19054 => interpretationOf library excessClaimedCreditsCode excessClaimedCreditsPlan
      .excessClaimedCredits .excessClaimedCredits excessClaimedCredits_every_paragraph (.ca19054 overstatedAdvances)
  | .ca19071 => interpretationOf library secondaryIncomeLiabilityCode secondaryIncomeLiabilityPlan
      .secondaryIncomeLiability .secondaryIncomeLiability secondaryIncomeLiability_every_paragraph (.ca19071 otherSecondaryExample)
  | .ca19072 => interpretationOf library secondaryIncomeLiabilityCode secondaryIncomeLiabilityPlan
      .secondaryIncomeLiability .secondaryIncomeLiability secondaryIncomeLiability_every_paragraph (.ca19072 otherSecondaryExample)
  | .ca19073 => interpretationOf library secondaryIncomeLiabilityCode secondaryIncomeLiabilityPlan
      .secondaryIncomeLiability .secondaryIncomeLiability secondaryIncomeLiability_every_paragraph (.ca19073 successiveTaxLiability)
  | .ca19074 => interpretationOf library secondaryIncomeLiabilityCode secondaryIncomeLiabilityPlan
      .secondaryIncomeLiability .secondaryIncomeLiability secondaryIncomeLiability_every_paragraph (.ca19074 successiveTaxLiability)
  | .ca19088 => interpretationOf library receivershipAndBankruptcyCode receivershipAndBankruptcyPlan
      .receivershipAndBankruptcy .receivershipAndBankruptcy receivershipAndBankruptcy_every_paragraph (.ca19088 {insolventTaxpayer with kind := .title11Estate})
  | .ca19089 => interpretationOf library receivershipAndBankruptcyCode receivershipAndBankruptcyPlan
      .receivershipAndBankruptcy .receivershipAndBankruptcy receivershipAndBankruptcy_every_paragraph (.ca19089 officerNoticeExample)
  | .ca19090 => interpretationOf library receivershipAndBankruptcyCode receivershipAndBankruptcyPlan
      .receivershipAndBankruptcy .receivershipAndBankruptcy receivershipAndBankruptcy_every_paragraph (.ca19090 insolventTaxpayer)
  | .ca19091 => interpretationOf library receivershipAndBankruptcyCode receivershipAndBankruptcyPlan
      .receivershipAndBankruptcy .receivershipAndBankruptcy receivershipAndBankruptcy_every_paragraph (.ca19091 dischargedReceiver)
  | .ca19092 => interpretationOf library receivershipAndBankruptcyCode receivershipAndBankruptcyPlan
      .receivershipAndBankruptcy .receivershipAndBankruptcy receivershipAndBankruptcy_every_paragraph (.ca19092 ⟨true,19089,true⟩)
  | .ca19093 => interpretationOf library cashJeopardyCode cashJeopardyPlan
      .cashJeopardy .cashJeopardy cashJeopardy_every_paragraph (.ca19093 unidentifiedCash)
  | .ca19081 => interpretationOf library threatenedIncomeCollectionCode threatenedIncomeCollectionPlan
      .threatenedIncomeCollection .threatenedIncomeCollection threatenedIncomeCollection_every_paragraph (.ca19081 collectionThreat)
  | .ca19082 => interpretationOf library threatenedIncomeCollectionCode threatenedIncomeCollectionPlan
      .threatenedIncomeCollection .threatenedIncomeCollection threatenedIncomeCollection_every_paragraph (.ca19082 {collectionThreat with terminationDeclared := true})
  | .ca19083 => interpretationOf library threatenedIncomeCollectionCode threatenedIncomeCollectionPlan
      .threatenedIncomeCollection .threatenedIncomeCollection threatenedIncomeCollection_every_paragraph (.ca19083 securedJeopardyAccount)
  | .ca19086 => interpretationOf library threatenedIncomeCollectionCode threatenedIncomeCollectionPlan
      .threatenedIncomeCollection .threatenedIncomeCollection threatenedIncomeCollection_every_paragraph (.ca19086 collectionThreat)
  | .ca19084 => interpretationOf library expeditedIncomeReliefCode expeditedIncomeReliefPlan
      .expeditedIncomeRelief .expeditedIncomeRelief expeditedIncomeRelief_every_paragraph (.ca19084 expeditedDocket)
  | .ca19085 => interpretationOf library expeditedIncomeReliefCode expeditedIncomeReliefPlan
      .expeditedIncomeRelief .expeditedIncomeRelief expeditedIncomeRelief_every_paragraph (.ca19085 expeditedDocket)
  | .ca19850 => interpretationOf library eitcPublicInformationCode eitcPublicInformationPlan
      .eitcPublicInformation .eitcPublicInformation eitcPublicInformation_every_paragraph (.ca19850 (creditNoticeAudience 2026))
  | .ca19851 => interpretationOf library eitcPublicInformationCode eitcPublicInformationPlan
      .eitcPublicInformation .eitcPublicInformation eitcPublicInformation_every_paragraph (.ca19851 (creditNoticeAudience 2026))
  | .ca19852 => interpretationOf library eitcPublicInformationCode eitcPublicInformationPlan
      .eitcPublicInformation .eitcPublicInformation eitcPublicInformation_every_paragraph (.ca19852 (creditNoticeAudience 2026))
  | .ca19853v20232771 => interpretationOf library eitcPublicInformationCode eitcPublicInformationPlan
      .eitcPublicInformation .eitcPublicInformation eitcPublicInformation_every_paragraph (.ca19853v20232771 (employerAidExample 2028))
  | .ca19853v20232772 => interpretationOf library eitcPublicInformationCode eitcPublicInformationPlan
      .eitcPublicInformation .eitcPublicInformation eitcPublicInformation_every_paragraph (.ca19853v20232772 (employerAidExample 2029))
  | .ca19854 => interpretationOf library eitcPublicInformationCode eitcPublicInformationPlan
      .eitcPublicInformation .eitcPublicInformation eitcPublicInformation_every_paragraph (.ca19854 missingFosterNotice)
  | .ca19551x3 => interpretationOf library eitcPublicInformationCode eitcPublicInformationPlan
      .eitcPublicInformation .eitcPublicInformation eitcPublicInformation_every_paragraph (.ca19551x3 outreachResponse)
  | .ca19001 => interpretationOf library incomePaymentObligationsCode incomePaymentObligationsPlan
      .incomePaymentObligations .incomePaymentObligations incomePaymentObligations_every_paragraph (.ca19001 statutoryIncomePayment)
  | .ca19009 => interpretationOf library incomePaymentObligationsCode incomePaymentObligationsPlan
      .incomePaymentObligations .incomePaymentObligations incomePaymentObligations_every_paragraph (.ca19009 collectorTrustExample)
  | .ca19008 => interpretationOf library incomePaymentObligationsCode incomePaymentObligationsPlan
      .incomePaymentObligations .incomePaymentObligations incomePaymentObligations_every_paragraph (.ca19008 installmentDispute)
  | .ca19006 => interpretationOf library jointIncomeTaxReliefCode jointIncomeTaxReliefPlan
      .jointIncomeTaxRelief .jointIncomeTaxRelief jointIncomeTaxRelief_every_paragraph (.ca19006 jointRevisionExample)
  | .ca19101 => interpretationOf library incomeInterestClockCode incomeInterestClockPlan
      .incomeInterestClock .incomeInterestClock incomeInterestClock_every_paragraph (.ca19101 largeIncomeArrear)
  | .ca19109 => interpretationOf library incomeInterestClockCode incomeInterestClockPlan
      .incomeInterestClock .incomeInterestClock incomeInterestClock_every_paragraph (.ca19109 emergencyMailDay)
  | .ca19116 => interpretationOf library incomeInterestClockCode incomeInterestClockPlan
      .incomeInterestClock .incomeInterestClock incomeInterestClock_every_paragraph (.ca19116 map12Suspension)
  | .ca19117 => interpretationOf library incomeInterestClockCode incomeInterestClockPlan
      .incomeInterestClock .incomeInterestClock incomeInterestClock_every_paragraph (.ca19117 ⟨true,⟨2026,6,4⟩,true,true,true,true,false⟩)
  | .ca19107 => interpretationOf library satisfactionByCreditCode satisfactionByCreditPlan
      .satisfactionByCredit .satisfactionByCredit satisfactionByCredit_every_paragraph (.ca19107 spousePermission)
  | .ca19108 => interpretationOf library satisfactionByCreditCode satisfactionByCreditPlan
      .satisfactionByCredit .satisfactionByCredit satisfactionByCredit_every_paragraph (.ca19108 creditOnDeath)
  | .ca19113 => interpretationOf library satisfactionByCreditCode satisfactionByCreditPlan
      .satisfactionByCredit .satisfactionByCredit satisfactionByCredit_every_paragraph (.ca19113 creditedOnJulyFirst)
  | .ca19114 => interpretationOf library taxYearCollectionCode taxYearCollectionPlan
      .taxYearCollection .taxYearCollection taxYearCollection_every_paragraph (.ca19114 pendingProbate)
  | .ca19255 => interpretationOf library taxYearCollectionCode taxYearCollectionPlan
      .taxYearCollection .taxYearCollection taxYearCollection_every_paragraph (.ca19255 oldStateDebt)
  | .ca19131 => interpretationOf library timelinessChargesCode timelinessChargesPlan
      .timelinessCharges .timelinessCharges timelinessCharges_every_paragraph (.ca19131 smallIncomeFailure)
  | .ca19132 => interpretationOf library timelinessChargesCode timelinessChargesPlan
      .timelinessCharges .timelinessCharges timelinessCharges_every_paragraph (.ca19132 timelyWhenExtended)
  | .ca19133 => interpretationOf library timelinessChargesCode timelinessChargesPlan
      .timelinessCharges .timelinessCharges timelinessCharges_every_paragraph (.ca19133 repeatedNonfiling)
  | .ca19135 => interpretationOf library timelinessChargesCode timelinessChargesPlan
      .timelinessCharges .timelinessCharges timelinessCharges_every_paragraph (.ca19135 forfeitedFiler)

def catalog : List Code := [
  .ca7286x30, .ca7286x31, .ca7286x32, .ca7286x33, .ca7286x34,
  .ca7286x35, .ca7286x36, .ca7286x37, .ca7286x38, .ca7286x40,
  .ca7286x65, .ca7290x5, .ca6010x5v19651960, .ca6010x5v2026236, .ca6010x5x1,
  .ca6054, .ca7202x1, .ca7254, .ca7051x3v1998151, .ca7051x3v20262319,
  .ca6009x5, .ca6052, .ca6201x55, .ca7051x1, .ca7051x2,
  .ca7051x5, .ca7205, .ca7263, .ca7261, .ca7262,
  .ca7200, .ca7201, .ca7207, .ca7221, .ca7222,
  .ca7223, .ca7224, .ca7225, .ca7226, .ca7204,
  .ca7209, .ca7271, .ca7269, .ca7204x1, .ca7212,
  .ca7204x3, .ca7271x1, .ca7272, .ca7273, .ca7204x4,
  .ca7273x2, .ca7274, .ca7203x5v19819515, .ca7203x5v19969401, .ca7210,
  .ca7211, .ca7282x3, .ca7267, .ca7275, .ca7276,
  .ca7277, .ca7279, .ca7279x5, .ca7279x6, .ca19057,
  .ca19058, .ca19061, .ca19064, .ca19066x5, .ca19087,
  .ca19041x5, .ca19052, .ca19054, .ca19071, .ca19072,
  .ca19073, .ca19074, .ca19088, .ca19089, .ca19090,
  .ca19091, .ca19092, .ca19093, .ca19081, .ca19082,
  .ca19083, .ca19086, .ca19084, .ca19085, .ca19850,
  .ca19851, .ca19852, .ca19853v20232771, .ca19853v20232772, .ca19854,
  .ca19551x3, .ca19001, .ca19009, .ca19008, .ca19006,
  .ca19101, .ca19109, .ca19116, .ca19117, .ca19107,
  .ca19108, .ca19113, .ca19114, .ca19255, .ca19131,
  .ca19132, .ca19133, .ca19135]
end TaxLaw.StateProcedureSanDiegoJusticeLaw
