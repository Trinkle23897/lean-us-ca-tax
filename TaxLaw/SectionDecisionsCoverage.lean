import TaxLaw.SectionDecisionsRules
namespace TaxLaw.SectionDecisionsLaw
open Lean
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def enactAccountsCode : EnactAccountsInput → Code
  | .readCA_17555 .. => .readCA_17555
  | .readCA_17556 .. => .readCA_17556
  | .readCA_24661_4 .. => .readCA_24661_4
  | .readCA_24668_1 .. => .readCA_24668_1
  | .readCA_24673 .. => .readCA_24673
  | .readCA_24679 .. => .readCA_24679

theorem enactAccounts_every_paragraph (x : EnactAccountsInput) :
    coveredRows (enactAccountsPlan x) (enactAccountsCode x).words ∧
    consequence ⟨enactAccountsCode x,some true,.enactAccounts x⟩ = .effect (.enactAccounts (decidePlan (enactAccountsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactAgencyFundsCode : EnactAgencyFundsInput → Code
  | .readUS_8001 .. => .readUS_8001
  | .readUS_8003 .. => .readUS_8003
  | .readUS_9500 .. => .readUS_9500
  | .readUS_9601 .. => .readUS_9601

theorem enactAgencyFunds_every_paragraph (x : EnactAgencyFundsInput) :
    coveredRows (enactAgencyFundsPlan x) (enactAgencyFundsCode x).words ∧
    consequence ⟨enactAgencyFundsCode x,some true,.enactAgencyFunds x⟩ = .effect (.enactAgencyFunds (decidePlan (enactAgencyFundsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactAlcoholLawCode : EnactAlcoholLawInput → Code
  | .readUS_5202 .. => .readUS_5202
  | .readUS_5212 .. => .readUS_5212
  | .readUS_5213 .. => .readUS_5213
  | .readUS_5231 .. => .readUS_5231
  | .readUS_5235 .. => .readUS_5235
  | .readUS_5236 .. => .readUS_5236
  | .readUS_5241 .. => .readUS_5241
  | .readUS_5242 .. => .readUS_5242
  | .readUS_5243 .. => .readUS_5243
  | .readUS_5274 .. => .readUS_5274
  | .readUS_5313 .. => .readUS_5313
  | .readUS_5352 .. => .readUS_5352
  | .readUS_5353 .. => .readUS_5353
  | .readUS_5354 .. => .readUS_5354
  | .readUS_5355 .. => .readUS_5355
  | .readUS_5356 .. => .readUS_5356
  | .readUS_5357 .. => .readUS_5357
  | .readUS_5361 .. => .readUS_5361
  | .readUS_5363 .. => .readUS_5363
  | .readUS_5364 .. => .readUS_5364
  | .readUS_5365 .. => .readUS_5365
  | .readUS_5366 .. => .readUS_5366
  | .readUS_5367 .. => .readUS_5367
  | .readUS_5369 .. => .readUS_5369
  | .readUS_5371 .. => .readUS_5371
  | .readUS_5372 .. => .readUS_5372
  | .readUS_5381 .. => .readUS_5381
  | .readUS_5391 .. => .readUS_5391

theorem enactAlcoholLaw_every_paragraph (x : EnactAlcoholLawInput) :
    coveredRows (enactAlcoholLawPlan x) (enactAlcoholLawCode x).words ∧
    consequence ⟨enactAlcoholLawCode x,some true,.enactAlcoholLaw x⟩ = .effect (.enactAlcoholLaw (decidePlan (enactAlcoholLawPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactAlcoholLawFromUS_5413Code : EnactAlcoholLawFromUS_5413Input → Code
  | .readUS_5413 .. => .readUS_5413
  | .readUS_5416 .. => .readUS_5416
  | .readUS_5417 .. => .readUS_5417
  | .readUS_5501 .. => .readUS_5501
  | .readUS_5503 .. => .readUS_5503
  | .readUS_5552 .. => .readUS_5552
  | .readUS_5554 .. => .readUS_5554
  | .readUS_5556 .. => .readUS_5556
  | .readUS_5559 .. => .readUS_5559
  | .readUS_5560 .. => .readUS_5560
  | .readUS_5561 .. => .readUS_5561
  | .readUS_5562 .. => .readUS_5562
  | .readUS_5602 .. => .readUS_5602
  | .readUS_5605 .. => .readUS_5605
  | .readUS_5606 .. => .readUS_5606
  | .readUS_5610 .. => .readUS_5610
  | .readUS_5611 .. => .readUS_5611
  | .readUS_5614 .. => .readUS_5614
  | .readUS_5662 .. => .readUS_5662
  | .readUS_5671 .. => .readUS_5671
  | .readUS_5672 .. => .readUS_5672
  | .readUS_5673 .. => .readUS_5673
  | .readUS_5682 .. => .readUS_5682
  | .readUS_5683 .. => .readUS_5683
  | .readUS_5687 .. => .readUS_5687
  | .readUS_5216 .. => .readUS_5216
  | .readUS_5512 .. => .readUS_5512
  | .readUS_5558 .. => .readUS_5558

theorem enactAlcoholLawFromUS_5413_every_paragraph (x : EnactAlcoholLawFromUS_5413Input) :
    coveredRows (enactAlcoholLawFromUS_5413Plan x) (enactAlcoholLawFromUS_5413Code x).words ∧
    consequence ⟨enactAlcoholLawFromUS_5413Code x,some true,.enactAlcoholLawFromUS_5413 x⟩ = .effect (.enactAlcoholLawFromUS_5413 (decidePlan (enactAlcoholLawFromUS_5413Plan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactAlcoholLawFromUS_5663Code : EnactAlcoholLawFromUS_5663Input → Code
  | .readUS_5663 .. => .readUS_5663

theorem enactAlcoholLawFromUS_5663_every_paragraph (x : EnactAlcoholLawFromUS_5663Input) :
    coveredRows (enactAlcoholLawFromUS_5663Plan x) (enactAlcoholLawFromUS_5663Code x).words ∧
    consequence ⟨enactAlcoholLawFromUS_5663Code x,some true,.enactAlcoholLawFromUS_5663 x⟩ = .effect (.enactAlcoholLawFromUS_5663 (decidePlan (enactAlcoholLawFromUS_5663Plan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactAllotCode : EnactAllotInput → Code
  | .readCA_100_01 .. => .readCA_100_01
  | .readCA_100_3_RTC100_3_199411673 .. => .readCA_100_3_RTC100_3_199411673
  | .readCA_100_3_RTC100_3_19976351 .. => .readCA_100_3_RTC100_3_19976351
  | .readCA_97_38 .. => .readCA_97_38

theorem enactAllot_every_paragraph (x : EnactAllotInput) :
    coveredRows (enactAllotPlan x) (enactAllotCode x).words ∧
    consequence ⟨enactAllotCode x,some true,.enactAllot x⟩ = .effect (.enactAllot (decidePlan (enactAllotPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactAltCode : EnactAltInput → Code
  | .readCA_23455_5 .. => .readCA_23455_5

theorem enactAlt_every_paragraph (x : EnactAltInput) :
    coveredRows (enactAltPlan x) (enactAltCode x).words ∧
    consequence ⟨enactAltCode x,some true,.enactAlt x⟩ = .effect (.enactAlt (decidePlan (enactAltPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactAssetSitusCode : EnactAssetSitusInput → Code
  | .readCA_1151 .. => .readCA_1151
  | .readCA_982 .. => .readCA_982
  | .readCA_985 .. => .readCA_985

theorem enactAssetSitus_every_paragraph (x : EnactAssetSitusInput) :
    coveredRows (enactAssetSitusPlan x) (enactAssetSitusCode x).words ∧
    consequence ⟨enactAssetSitusCode x,some true,.enactAssetSitus x⟩ = .effect (.enactAssetSitus (decidePlan (enactAssetSitusPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactAssetsCode : EnactAssetsInput → Code
  | .readCA_18151_5 .. => .readCA_18151_5
  | .readCA_18151_9 .. => .readCA_18151_9
  | .readCA_18154 .. => .readCA_18154
  | .readCA_18155_5 .. => .readCA_18155_5
  | .readCA_18155_6 .. => .readCA_18155_6
  | .readCA_18177 .. => .readCA_18177
  | .readCA_18181 .. => .readCA_18181

theorem enactAssets_every_paragraph (x : EnactAssetsInput) :
    coveredRows (enactAssetsPlan x) (enactAssetsCode x).words ∧
    consequence ⟨enactAssetsCode x,some true,.enactAssets x⟩ = .effect (.enactAssets (decidePlan (enactAssetsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactBaseYearCode : EnactBaseYearInput → Code
  | .readCA_50 .. => .readCA_50
  | .readCA_71 .. => .readCA_71

theorem enactBaseYear_every_paragraph (x : EnactBaseYearInput) :
    coveredRows (enactBaseYearPlan x) (enactBaseYearCode x).words ∧
    consequence ⟨enactBaseYearCode x,some true,.enactBaseYear x⟩ = .effect (.enactBaseYear (decidePlan (enactBaseYearPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactBillPaymentCode : EnactBillPaymentInput → Code
  | .readCA_2501 .. => .readCA_2501
  | .readCA_2506 .. => .readCA_2506
  | .readCA_2509_1 .. => .readCA_2509_1
  | .readCA_2631 .. => .readCA_2631
  | .readCA_2781 .. => .readCA_2781
  | .readCA_2782 .. => .readCA_2782
  | .readCA_2827 .. => .readCA_2827
  | .readCA_2859 .. => .readCA_2859

theorem enactBillPayment_every_paragraph (x : EnactBillPaymentInput) :
    coveredRows (enactBillPaymentPlan x) (enactBillPaymentCode x).words ∧
    consequence ⟨enactBillPaymentCode x,some true,.enactBillPayment x⟩ = .effect (.enactBillPayment (decidePlan (enactBillPaymentPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactBoardRollCode : EnactBoardRollInput → Code
  | .readCA_723_1 .. => .readCA_723_1
  | .readCA_731 .. => .readCA_731
  | .readCA_732 .. => .readCA_732
  | .readCA_745 .. => .readCA_745
  | .readCA_746 .. => .readCA_746
  | .readCA_829 .. => .readCA_829
  | .readCA_862 .. => .readCA_862
  | .readCA_866 .. => .readCA_866

theorem enactBoardRoll_every_paragraph (x : EnactBoardRollInput) :
    coveredRows (enactBoardRollPlan x) (enactBoardRollCode x).words ∧
    consequence ⟨enactBoardRollCode x,some true,.enactBoardRoll x⟩ = .effect (.enactBoardRoll (decidePlan (enactBoardRollPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactCharityCode : EnactCharityInput → Code
  | .readCA_24357_3 .. => .readCA_24357_3
  | .readCA_24357_6 .. => .readCA_24357_6

theorem enactCharity_every_paragraph (x : EnactCharityInput) :
    coveredRows (enactCharityPlan x) (enactCharityCode x).words ∧
    consequence ⟨enactCharityCode x,some true,.enactCharity x⟩ = .effect (.enactCharity (decidePlan (enactCharityPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactCharityDutyCode : EnactCharityDutyInput → Code
  | .readUS_4959 .. => .readUS_4959

theorem enactCharityDuty_every_paragraph (x : EnactCharityDutyInput) :
    coveredRows (enactCharityDutyPlan x) (enactCharityDutyCode x).words ∧
    consequence ⟨enactCharityDutyCode x,some true,.enactCharityDuty x⟩ = .effect (.enactCharityDuty (decidePlan (enactCharityDutyPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactCheckoffCode : EnactCheckoffInput → Code
  | .readUS_9001 .. => .readUS_9001
  | .readUS_9031 .. => .readUS_9031

theorem enactCheckoff_every_paragraph (x : EnactCheckoffInput) :
    coveredRows (enactCheckoffPlan x) (enactCheckoffCode x).words ∧
    consequence ⟨enactCheckoffCode x,some true,.enactCheckoff x⟩ = .effect (.enactCheckoff (decidePlan (enactCheckoffPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactCivicPropertyCode : EnactCivicPropertyInput → Code
  | .readCA_203_5 .. => .readCA_203_5
  | .readCA_208 .. => .readCA_208
  | .readCA_235 .. => .readCA_235

theorem enactCivicProperty_every_paragraph (x : EnactCivicPropertyInput) :
    coveredRows (enactCivicPropertyPlan x) (enactCivicPropertyCode x).words ∧
    consequence ⟨enactCivicPropertyCode x,some true,.enactCivicProperty x⟩ = .effect (.enactCivicProperty (decidePlan (enactCivicPropertyPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactCompanyLifeCode : EnactCompanyLifeInput → Code
  | .readCA_23303 .. => .readCA_23303
  | .readCA_23304_5 .. => .readCA_23304_5
  | .readCA_23305b .. => .readCA_23305b
  | .readCA_23364 .. => .readCA_23364
  | .readCA_23364a .. => .readCA_23364a

theorem enactCompanyLife_every_paragraph (x : EnactCompanyLifeInput) :
    coveredRows (enactCompanyLifePlan x) (enactCompanyLifeCode x).words ∧
    consequence ⟨enactCompanyLifeCode x,some true,.enactCompanyLife x⟩ = .effect (.enactCompanyLife (decidePlan (enactCompanyLifePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .readCA_17555 => interpretationOf library enactAccountsCode enactAccountsPlan
      .enactAccounts .enactAccounts enactAccounts_every_paragraph (.readCA_17555 ((true, true)))
  | .readCA_17556 => interpretationOf library enactAccountsCode enactAccountsPlan
      .enactAccounts .enactAccounts enactAccounts_every_paragraph (.readCA_17556 (⟨true, true, true, true, 125⟩))
  | .readCA_24661_4 => interpretationOf library enactAccountsCode enactAccountsPlan
      .enactAccounts .enactAccounts enactAccounts_every_paragraph (.readCA_24661_4 ((false, ⟨none, none, none, false, false, false⟩)))
  | .readCA_24668_1 => interpretationOf library enactAccountsCode enactAccountsPlan
      .enactAccounts .enactAccounts enactAccounts_every_paragraph (.readCA_24668_1 ((true, (true, true))))
  | .readCA_24673 => interpretationOf library enactAccountsCode enactAccountsPlan
      .enactAccounts .enactAccounts enactAccounts_every_paragraph (.readCA_24673 ((true, (true, (true, false)))))
  | .readCA_24679 => interpretationOf library enactAccountsCode enactAccountsPlan
      .enactAccounts .enactAccounts enactAccounts_every_paragraph (.readCA_24679 ((1, 2)))
  | .readUS_8001 => interpretationOf library enactAgencyFundsCode enactAgencyFundsPlan
      .enactAgencyFunds .enactAgencyFunds enactAgencyFunds_every_paragraph (.readUS_8001 (.unit))
  | .readUS_8003 => interpretationOf library enactAgencyFundsCode enactAgencyFundsPlan
      .enactAgencyFunds .enactAgencyFunds enactAgencyFunds_every_paragraph (.readUS_8003 ((true, true)))
  | .readUS_9500 => interpretationOf library enactAgencyFundsCode enactAgencyFundsPlan
      .enactAgencyFunds .enactAgencyFunds enactAgencyFunds_every_paragraph (.readUS_9500 (.unit))
  | .readUS_9601 => interpretationOf library enactAgencyFundsCode enactAgencyFundsPlan
      .enactAgencyFunds .enactAgencyFunds enactAgencyFunds_every_paragraph (.readUS_9601 ((125, 125)))
  | .readUS_5202 => interpretationOf library enactAlcoholLawCode enactAlcoholLawPlan
      .enactAlcoholLaw .enactAlcoholLaw enactAlcoholLaw_every_paragraph (.readUS_5202 (true))
  | .readUS_5212 => interpretationOf library enactAlcoholLawCode enactAlcoholLawPlan
      .enactAlcoholLaw .enactAlcoholLaw enactAlcoholLaw_every_paragraph (.readUS_5212 (⟨true, true, true, true, 2025, true, true⟩))
  | .readUS_5213 => interpretationOf library enactAlcoholLawCode enactAlcoholLawPlan
      .enactAlcoholLaw .enactAlcoholLaw enactAlcoholLaw_every_paragraph ((let (x1,x2,x3) : TaxLaw.DrinkTaxes.Bonds × Bool × Bool := (⟨true, false, true, true, true, true, true, true, true⟩, (true, true)); .readUS_5213 x1 x2 x3))
  | .readUS_5231 => interpretationOf library enactAlcoholLawCode enactAlcoholLawPlan
      .enactAlcoholLaw .enactAlcoholLaw enactAlcoholLaw_every_paragraph (.readUS_5231 (true))
  | .readUS_5235 => interpretationOf library enactAlcoholLawCode enactAlcoholLawPlan
      .enactAlcoholLaw .enactAlcoholLaw enactAlcoholLaw_every_paragraph (.readUS_5235 ((true, (true, true))))
  | .readUS_5236 => interpretationOf library enactAlcoholLawCode enactAlcoholLawPlan
      .enactAlcoholLaw .enactAlcoholLaw enactAlcoholLaw_every_paragraph ((let (x1,x2) : Bool × Bool := (true, true); .readUS_5236 x1 x2))
  | .readUS_5241 => interpretationOf library enactAlcoholLawCode enactAlcoholLawPlan
      .enactAlcoholLaw .enactAlcoholLaw enactAlcoholLaw_every_paragraph (.readUS_5241 ((true, (true, true))))
  | .readUS_5242 => interpretationOf library enactAlcoholLawCode enactAlcoholLawPlan
      .enactAlcoholLaw .enactAlcoholLaw enactAlcoholLaw_every_paragraph (.readUS_5242 (true))
  | .readUS_5243 => interpretationOf library enactAlcoholLawCode enactAlcoholLawPlan
      .enactAlcoholLaw .enactAlcoholLaw enactAlcoholLaw_every_paragraph (.readUS_5243 ((true, (true, true))))
  | .readUS_5274 => interpretationOf library enactAlcoholLawCode enactAlcoholLawPlan
      .enactAlcoholLaw .enactAlcoholLaw enactAlcoholLaw_every_paragraph (.readUS_5274 (true))
  | .readUS_5313 => interpretationOf library enactAlcoholLawCode enactAlcoholLawPlan
      .enactAlcoholLaw .enactAlcoholLaw enactAlcoholLaw_every_paragraph (.readUS_5313 ((true, (true, true))))
  | .readUS_5352 => interpretationOf library enactAlcoholLawCode enactAlcoholLawPlan
      .enactAlcoholLaw .enactAlcoholLaw enactAlcoholLaw_every_paragraph (.readUS_5352 (true))
  | .readUS_5353 => interpretationOf library enactAlcoholLawCode enactAlcoholLawPlan
      .enactAlcoholLaw .enactAlcoholLaw enactAlcoholLaw_every_paragraph (.readUS_5353 ((true, (true, true))))
  | .readUS_5354 => interpretationOf library enactAlcoholLawCode enactAlcoholLawPlan
      .enactAlcoholLaw .enactAlcoholLaw enactAlcoholLaw_every_paragraph (.readUS_5354 (⟨125, true, 125, true, 125⟩))
  | .readUS_5355 => interpretationOf library enactAlcoholLawCode enactAlcoholLawPlan
      .enactAlcoholLaw .enactAlcoholLaw enactAlcoholLaw_every_paragraph (.readUS_5355 (⟨true, false, true, true, true, true, true, true, true⟩))
  | .readUS_5356 => interpretationOf library enactAlcoholLawCode enactAlcoholLawPlan
      .enactAlcoholLaw .enactAlcoholLaw enactAlcoholLaw_every_paragraph (.readUS_5356 (true))
  | .readUS_5357 => interpretationOf library enactAlcoholLawCode enactAlcoholLawPlan
      .enactAlcoholLaw .enactAlcoholLaw enactAlcoholLaw_every_paragraph (.readUS_5357 (true))
  | .readUS_5361 => interpretationOf library enactAlcoholLawCode enactAlcoholLawPlan
      .enactAlcoholLaw .enactAlcoholLaw enactAlcoholLaw_every_paragraph (.readUS_5361 ((true, (⟨2025, 5, 15⟩, (⟨2025, 5, 15⟩, (true, (true, 125)))))))
  | .readUS_5363 => interpretationOf library enactAlcoholLawCode enactAlcoholLawPlan
      .enactAlcoholLaw .enactAlcoholLaw enactAlcoholLaw_every_paragraph (.readUS_5363 ((true, (true, true))))
  | .readUS_5364 => interpretationOf library enactAlcoholLawCode enactAlcoholLawPlan
      .enactAlcoholLaw .enactAlcoholLaw enactAlcoholLaw_every_paragraph (.readUS_5364 ((true, (true, true))))
  | .readUS_5365 => interpretationOf library enactAlcoholLawCode enactAlcoholLawPlan
      .enactAlcoholLaw .enactAlcoholLaw enactAlcoholLaw_every_paragraph (.readUS_5365 (true))
  | .readUS_5366 => interpretationOf library enactAlcoholLawCode enactAlcoholLawPlan
      .enactAlcoholLaw .enactAlcoholLaw enactAlcoholLaw_every_paragraph (.readUS_5366 (true))
  | .readUS_5367 => interpretationOf library enactAlcoholLawCode enactAlcoholLawPlan
      .enactAlcoholLaw .enactAlcoholLaw enactAlcoholLaw_every_paragraph (.readUS_5367 (true))
  | .readUS_5369 => interpretationOf library enactAlcoholLawCode enactAlcoholLawPlan
      .enactAlcoholLaw .enactAlcoholLaw enactAlcoholLaw_every_paragraph (.readUS_5369 (true))
  | .readUS_5371 => interpretationOf library enactAlcoholLawCode enactAlcoholLawPlan
      .enactAlcoholLaw .enactAlcoholLaw enactAlcoholLaw_every_paragraph ((let (x1,x2,x3) : Nat × Nat × Nat := (125, (125, 125)); .readUS_5371 x1 x2 x3))
  | .readUS_5372 => interpretationOf library enactAlcoholLawCode enactAlcoholLawPlan
      .enactAlcoholLaw .enactAlcoholLaw enactAlcoholLaw_every_paragraph (.readUS_5372 ((true, (true, true))))
  | .readUS_5381 => interpretationOf library enactAlcoholLawCode enactAlcoholLawPlan
      .enactAlcoholLaw .enactAlcoholLaw enactAlcoholLaw_every_paragraph (.readUS_5381 (⟨true, true, true, 500, 500, true, true, true, true, true, true, true⟩))
  | .readUS_5391 => interpretationOf library enactAlcoholLawCode enactAlcoholLawPlan
      .enactAlcoholLaw .enactAlcoholLaw enactAlcoholLaw_every_paragraph (.readUS_5391 ((true, false)))
  | .readUS_5413 => interpretationOf library enactAlcoholLawFromUS_5413Code enactAlcoholLawFromUS_5413Plan
      .enactAlcoholLawFromUS_5413 .enactAlcoholLawFromUS_5413 enactAlcoholLawFromUS_5413_every_paragraph (.readUS_5413 (true))
  | .readUS_5416 => interpretationOf library enactAlcoholLawFromUS_5413Code enactAlcoholLawFromUS_5413Plan
      .enactAlcoholLawFromUS_5413 .enactAlcoholLawFromUS_5413 enactAlcoholLawFromUS_5413_every_paragraph ((let (x1,x2) : Bool × Bool := (true, true); .readUS_5416 x1 x2))
  | .readUS_5417 => interpretationOf library enactAlcoholLawFromUS_5413Code enactAlcoholLawFromUS_5413Plan
      .enactAlcoholLawFromUS_5413 .enactAlcoholLawFromUS_5413 enactAlcoholLawFromUS_5413_every_paragraph (.readUS_5417 ((true, (true, true))))
  | .readUS_5501 => interpretationOf library enactAlcoholLawFromUS_5413Code enactAlcoholLawFromUS_5413Plan
      .enactAlcoholLawFromUS_5413 .enactAlcoholLawFromUS_5413 enactAlcoholLawFromUS_5413_every_paragraph (.readUS_5501 (⟨true, true, 500, true, 500⟩))
  | .readUS_5503 => interpretationOf library enactAlcoholLawFromUS_5413Code enactAlcoholLawFromUS_5413Plan
      .enactAlcoholLawFromUS_5413 .enactAlcoholLawFromUS_5413 enactAlcoholLawFromUS_5413_every_paragraph (.readUS_5503 (true))
  | .readUS_5552 => interpretationOf library enactAlcoholLawFromUS_5413Code enactAlcoholLawFromUS_5413Plan
      .enactAlcoholLawFromUS_5413 .enactAlcoholLawFromUS_5413 enactAlcoholLawFromUS_5413_every_paragraph (.readUS_5552 (true))
  | .readUS_5554 => interpretationOf library enactAlcoholLawFromUS_5413Code enactAlcoholLawFromUS_5413Plan
      .enactAlcoholLawFromUS_5413 .enactAlcoholLawFromUS_5413 enactAlcoholLawFromUS_5413_every_paragraph (.readUS_5554 ((.taxPayment, true)))
  | .readUS_5556 => interpretationOf library enactAlcoholLawFromUS_5413Code enactAlcoholLawFromUS_5413Plan
      .enactAlcoholLawFromUS_5413 .enactAlcoholLawFromUS_5413 enactAlcoholLawFromUS_5413_every_paragraph (.readUS_5556 (true))
  | .readUS_5559 => interpretationOf library enactAlcoholLawFromUS_5413Code enactAlcoholLawFromUS_5413Plan
      .enactAlcoholLawFromUS_5413 .enactAlcoholLawFromUS_5413 enactAlcoholLawFromUS_5413_every_paragraph (.readUS_5559 (true))
  | .readUS_5560 => interpretationOf library enactAlcoholLawFromUS_5413Code enactAlcoholLawFromUS_5413Plan
      .enactAlcoholLawFromUS_5413 .enactAlcoholLawFromUS_5413 enactAlcoholLawFromUS_5413_every_paragraph (.readUS_5560 ((true, false)))
  | .readUS_5561 => interpretationOf library enactAlcoholLawFromUS_5413Code enactAlcoholLawFromUS_5413Plan
      .enactAlcoholLawFromUS_5413 .enactAlcoholLawFromUS_5413 enactAlcoholLawFromUS_5413_every_paragraph (.readUS_5561 ((.taxPayment, true)))
  | .readUS_5562 => interpretationOf library enactAlcoholLawFromUS_5413Code enactAlcoholLawFromUS_5413Plan
      .enactAlcoholLawFromUS_5413 .enactAlcoholLawFromUS_5413 enactAlcoholLawFromUS_5413_every_paragraph (.readUS_5562 ((.taxPayment, true)))
  | .readUS_5602 => interpretationOf library enactAlcoholLawFromUS_5413Code enactAlcoholLawFromUS_5413Plan
      .enactAlcoholLawFromUS_5413 .enactAlcoholLawFromUS_5413 enactAlcoholLawFromUS_5413_every_paragraph ((let (x1,x2,x3) : Bool × Bool × Bool := (true, (true, true)); .readUS_5602 x1 x2 x3))
  | .readUS_5605 => interpretationOf library enactAlcoholLawFromUS_5413Code enactAlcoholLawFromUS_5413Plan
      .enactAlcoholLawFromUS_5413 .enactAlcoholLawFromUS_5413 enactAlcoholLawFromUS_5413_every_paragraph (.readUS_5605 ((true, true)))
  | .readUS_5606 => interpretationOf library enactAlcoholLawFromUS_5413Code enactAlcoholLawFromUS_5413Plan
      .enactAlcoholLawFromUS_5413 .enactAlcoholLawFromUS_5413 enactAlcoholLawFromUS_5413_every_paragraph (.readUS_5606 (true))
  | .readUS_5610 => interpretationOf library enactAlcoholLawFromUS_5413Code enactAlcoholLawFromUS_5413Plan
      .enactAlcoholLawFromUS_5413 .enactAlcoholLawFromUS_5413 enactAlcoholLawFromUS_5413_every_paragraph (.readUS_5610 (true))
  | .readUS_5611 => interpretationOf library enactAlcoholLawFromUS_5413Code enactAlcoholLawFromUS_5413Plan
      .enactAlcoholLawFromUS_5413 .enactAlcoholLawFromUS_5413 enactAlcoholLawFromUS_5413_every_paragraph ((let (x1,x2,x3,x4,x5) : Bool × Nat × Nat × Nat × Bool := (true, (3, (3, (3, true)))); .readUS_5611 x1 x2 x3 x4 x5))
  | .readUS_5614 => interpretationOf library enactAlcoholLawFromUS_5413Code enactAlcoholLawFromUS_5413Plan
      .enactAlcoholLawFromUS_5413 .enactAlcoholLawFromUS_5413 enactAlcoholLawFromUS_5413_every_paragraph ((let (x1,x2) : Bool × Bool := (true, true); .readUS_5614 x1 x2))
  | .readUS_5662 => interpretationOf library enactAlcoholLawFromUS_5413Code enactAlcoholLawFromUS_5413Plan
      .enactAlcoholLawFromUS_5413 .enactAlcoholLawFromUS_5413 enactAlcoholLawFromUS_5413_every_paragraph ((let (x1,x2) : Bool × Bool := (true, false); .readUS_5662 x1 x2))
  | .readUS_5671 => interpretationOf library enactAlcoholLawFromUS_5413Code enactAlcoholLawFromUS_5413Plan
      .enactAlcoholLawFromUS_5413 .enactAlcoholLawFromUS_5413 enactAlcoholLawFromUS_5413_every_paragraph ((let (x1,x2) : Bool × Bool := (true, true); .readUS_5671 x1 x2))
  | .readUS_5672 => interpretationOf library enactAlcoholLawFromUS_5413Code enactAlcoholLawFromUS_5413Plan
      .enactAlcoholLawFromUS_5413 .enactAlcoholLawFromUS_5413 enactAlcoholLawFromUS_5413_every_paragraph ((let (x1,x2) : Bool × Bool := (true, false); .readUS_5672 x1 x2))
  | .readUS_5673 => interpretationOf library enactAlcoholLawFromUS_5413Code enactAlcoholLawFromUS_5413Plan
      .enactAlcoholLawFromUS_5413 .enactAlcoholLawFromUS_5413 enactAlcoholLawFromUS_5413_every_paragraph (.readUS_5673 ((true, (true, true))))
  | .readUS_5682 => interpretationOf library enactAlcoholLawFromUS_5413Code enactAlcoholLawFromUS_5413Plan
      .enactAlcoholLawFromUS_5413 .enactAlcoholLawFromUS_5413 enactAlcoholLawFromUS_5413_every_paragraph (.readUS_5682 (true))
  | .readUS_5683 => interpretationOf library enactAlcoholLawFromUS_5413Code enactAlcoholLawFromUS_5413Plan
      .enactAlcoholLawFromUS_5413 .enactAlcoholLawFromUS_5413 enactAlcoholLawFromUS_5413_every_paragraph (.readUS_5683 (true))
  | .readUS_5687 => interpretationOf library enactAlcoholLawFromUS_5413Code enactAlcoholLawFromUS_5413Plan
      .enactAlcoholLawFromUS_5413 .enactAlcoholLawFromUS_5413 enactAlcoholLawFromUS_5413_every_paragraph ((let (x1,x2) : Bool × Bool := (true, false); .readUS_5687 x1 x2))
  | .readUS_5216 => interpretationOf library enactAlcoholLawFromUS_5413Code enactAlcoholLawFromUS_5413Plan
      .enactAlcoholLawFromUS_5413 .enactAlcoholLawFromUS_5413 enactAlcoholLawFromUS_5413_every_paragraph (.readUS_5216 (true))
  | .readUS_5512 => interpretationOf library enactAlcoholLawFromUS_5413Code enactAlcoholLawFromUS_5413Plan
      .enactAlcoholLawFromUS_5413 .enactAlcoholLawFromUS_5413 enactAlcoholLawFromUS_5413_every_paragraph ((let (x1,x2,x3) : Bool × Nat × Bool := (true, (125, true)); .readUS_5512 x1 x2 x3))
  | .readUS_5558 => interpretationOf library enactAlcoholLawFromUS_5413Code enactAlcoholLawFromUS_5413Plan
      .enactAlcoholLawFromUS_5413 .enactAlcoholLawFromUS_5413 enactAlcoholLawFromUS_5413_every_paragraph (.readUS_5558 (true))
  | .readUS_5663 => interpretationOf library enactAlcoholLawFromUS_5663Code enactAlcoholLawFromUS_5663Plan
      .enactAlcoholLawFromUS_5663 .enactAlcoholLawFromUS_5663 enactAlcoholLawFromUS_5663_every_paragraph (.readUS_5663 (.unit))
  | .readCA_100_01 => interpretationOf library enactAllotCode enactAllotPlan
      .enactAllot .enactAllot enactAllot_every_paragraph (.readCA_100_01 ((20251231, true)))
  | .readCA_100_3_RTC100_3_199411673 => interpretationOf library enactAllotCode enactAllotPlan
      .enactAllot .enactAllot enactAllot_every_paragraph (.readCA_100_3_RTC100_3_199411673 ((true, 1993)))
  | .readCA_100_3_RTC100_3_19976351 => interpretationOf library enactAllotCode enactAllotPlan
      .enactAllot .enactAllot enactAllot_every_paragraph (.readCA_100_3_RTC100_3_19976351 ((true, (20250101, true))))
  | .readCA_97_38 => interpretationOf library enactAllotCode enactAllotPlan
      .enactAllot .enactAllot enactAllot_every_paragraph ((let (x1,x2,x3,x4,x5,x6) : String × Nat × Bool × Nat × Nat × Nat := ("Marin", (1993, (true, (1993, (1993, 1993))))); .readCA_97_38 x1 x2 x3 x4 x5 x6))
  | .readCA_23455_5 => interpretationOf library enactAltCode enactAltPlan
      .enactAlt .enactAlt enactAlt_every_paragraph (.readCA_23455_5 ((.franchise, true)))
  | .readCA_1151 => interpretationOf library enactAssetSitusCode enactAssetSitusPlan
      .enactAssetSitus .enactAssetSitus enactAssetSitus_every_paragraph (.readCA_1151 ({ fiscalStart := 2025, certifiedOrScheduledTaxi := true, regularContactAndFederalPermission := true, priorCalendarFleetAndRouteRecordsConfirmed := true, flightsAfterEntry := [{ airportShareOfStandardTimeHalfMinutes := 24, departuresEachWayCountedOnce := 200 }], groundMinutesAfterEntry := 15600, heavyMaintenanceClaimedMinutes := 7200, withdrawnAndSubstantiated := some false, fleetWorldwideMinutes := 527040, valueDollars := 26352000 }))
  | .readCA_982 => interpretationOf library enactAssetSitusCode enactAssetSitusPlan
      .enactAssetSitus .enactAssetSitus enactAssetSitus_every_paragraph ((let (x1,x2,x3,x4,x5) : Bool × Bool × Nat × Nat × Nat := (true, (true, (125, (125, 125)))); .readCA_982 x1 x2 x3 x4 x5))
  | .readCA_985 => interpretationOf library enactAssetSitusCode enactAssetSitusPlan
      .enactAssetSitus .enactAssetSitus enactAssetSitus_every_paragraph ((let (x1,x2,x3) : Bool × Nat × Nat := (true, (125, 125)); .readCA_985 x1 x2 x3))
  | .readCA_18151_5 => interpretationOf library enactAssetsCode enactAssetsPlan
      .enactAssets .enactAssets enactAssets_every_paragraph (.readCA_18151_5 (.preferred301DivisionA))
  | .readCA_18151_9 => interpretationOf library enactAssetsCode enactAssetsPlan
      .enactAssets .enactAssets enactAssets_every_paragraph (.readCA_18151_9 (.patent13314in1221or1231))
  | .readCA_18154 => interpretationOf library enactAssetsCode enactAssetsPlan
      .enactAssets .enactAssets enactAssets_every_paragraph (.readCA_18154 ((true, 20100909)))
  | .readCA_18155_5 => interpretationOf library enactAssetsCode enactAssetsPlan
      .enactAssets .enactAssets enactAssets_every_paragraph (.readCA_18155_5 (125))
  | .readCA_18155_6 => interpretationOf library enactAssetsCode enactAssetsPlan
      .enactAssets .enactAssets enactAssets_every_paragraph (.readCA_18155_6 ((125, 125)))
  | .readCA_18177 => interpretationOf library enactAssetsCode enactAssetsPlan
      .enactAssets .enactAssets enactAssets_every_paragraph (.readCA_18177 (true))
  | .readCA_18181 => interpretationOf library enactAssetsCode enactAssetsPlan
      .enactAssets .enactAssets enactAssets_every_paragraph (.readCA_18181 (.partVIofP))
  | .readCA_50 => interpretationOf library enactBaseYearCode enactBaseYearPlan
      .enactBaseYear .enactBaseYear enactBaseYear_every_paragraph (.readCA_50 (⟨true, .purchaseOrChange, 125, 125, 125, 125⟩))
  | .readCA_71 => interpretationOf library enactBaseYearCode enactBaseYearPlan
      .enactBaseYear .enactBaseYear enactBaseYear_every_paragraph (.readCA_71 (⟨true, .completion, 125, 125, 125, 125⟩))
  | .readCA_2501 => interpretationOf library enactBillPaymentCode enactBillPaymentPlan
      .enactBillPayment .enactBillPayment enactBillPayment_every_paragraph ((let (x1,x2) : TaxLaw.BillPayment.Tender × Bool := (.currency, true); .readCA_2501 x1 x2))
  | .readCA_2506 => interpretationOf library enactBillPaymentCode enactBillPaymentPlan
      .enactBillPayment .enactBillPayment enactBillPayment_every_paragraph ((let (x1,x2) : TaxLaw.BillPayment.Clearance × TaxLaw.Date := (.complete, ⟨2025, 5, 15⟩); .readCA_2506 x1 x2))
  | .readCA_2509_1 => interpretationOf library enactBillPaymentCode enactBillPaymentPlan
      .enactBillPayment .enactBillPayment enactBillPayment_every_paragraph ((let (x1,x2,x3,x4) : TaxLaw.BillPayment.Clearance × TaxLaw.Date × Nat × Nat := (.pending, (⟨2025, 5, 15⟩, (125, 125))); .readCA_2509_1 x1 x2 x3 x4))
  | .readCA_2631 => interpretationOf library enactBillPaymentCode enactBillPaymentPlan
      .enactBillPayment .enactBillPayment enactBillPayment_every_paragraph (.readCA_2631 (125))
  | .readCA_2781 => interpretationOf library enactBillPaymentCode enactBillPaymentPlan
      .enactBillPayment .enactBillPayment enactBillPayment_every_paragraph (.readCA_2781 ({ paidSameSpecificTax := true, originalIrrevocable := some { year := 2025, month := 4, day := 10 }, replicateFinal := some { year := 2025, month := 4, day := 10 }, priorControllerPayment2514 := false, exemptFromInterest := false, duplicatePaidCents := 999900, verifiedCountyPoolBP := 365, ordinary365DayCountVerified := true, returnedDay := { year := 2025, month := 6, day := 19 } }))
  | .readCA_2782 => interpretationOf library enactBillPaymentCode enactBillPaymentPlan
      .enactBillPayment .enactBillPayment enactBillPayment_every_paragraph (.readCA_2782 ({ paidSameSpecificTax := true, originalIrrevocable := some { year := 2025, month := 4, day := 10 }, replicateFinal := some { year := 2025, month := 4, day := 10 }, priorControllerPayment2514 := false, exemptFromInterest := false, duplicatePaidCents := 999900, verifiedCountyPoolBP := 365, ordinary365DayCountVerified := true, returnedDay := { year := 2025, month := 6, day := 19 } }))
  | .readCA_2827 => interpretationOf library enactBillPaymentCode enactBillPaymentPlan
      .enactBillPayment .enactBillPayment enactBillPayment_every_paragraph (.readCA_2827 ({ legalApplicationAndLienAllocations := true, lateMap := false, localMapExceptionOrSingleParcel := false, parts := 4, localNumberException := false, existingHousingDivision := false, mapOrCertifiedWaiver := false, partRealDollars := 200000, entireRealDollars := 800000, landLevyOnPartCents := 200000, wholeLandLevyCents := 800000, identifiedPersonalOnPartCents := some 90000, entirePersonalCents := 90000, certifiedFixedLienPartCents := 11000, totalFixedLienCents := 110000, allPenaltiesCents := 80000, allCostsCents := 4000 }))
  | .readCA_2859 => interpretationOf library enactBillPaymentCode enactBillPaymentPlan
      .enactBillPayment .enactBillPayment enactBillPayment_every_paragraph (.readCA_2859 (125))
  | .readCA_723_1 => interpretationOf library enactBoardRollCode enactBoardRollPlan
      .enactBoardRoll .enactBoardRoll enactBoardRoll_every_paragraph ((let (x1,x2,x3) : Bool × Bool × Bool := (true, (true, true)); .readCA_723_1 x1 x2 x3))
  | .readCA_731 => interpretationOf library enactBoardRollCode enactBoardRollPlan
      .enactBoardRoll .enactBoardRoll enactBoardRoll_every_paragraph (.readCA_731 (⟨.unit, ⟨2025, 5, 15⟩, (.cons ⟨2025, 5, 15⟩ []), none, true, ⟨2025, 5, 15⟩, true, true, 125, none, true⟩))
  | .readCA_732 => interpretationOf library enactBoardRollCode enactBoardRollPlan
      .enactBoardRoll .enactBoardRoll enactBoardRoll_every_paragraph (.readCA_732 ({ kind := TaxLaw.BoardRoll.Contest.other, noticeMailed := { year := 2025, month := 5, day := 28 }, closedDays := [], extensionApprovedThrough := none, firstWrittenTimelyExtension := false, delivered := { year := 2025, month := 9, day := 22 }, inWritingSignedSpecificAtHeadquarters := true, attacksTotal := true, assessedDollars := 1000000, correctedAfterHearingDollars := some 800000, correctionToSucceedingRoll := true }))
  | .readCA_745 => interpretationOf library enactBoardRollCode enactBoardRollPlan
      .enactBoardRoll .enactBoardRoll enactBoardRoll_every_paragraph ((let (x1,x2) : TaxLaw.BoardRoll.RollKind × List Nat := (.unitary, (.cons 125 [])); .readCA_745 x1 x2))
  | .readCA_746 => interpretationOf library enactBoardRollCode enactBoardRollPlan
      .enactBoardRoll .enactBoardRoll enactBoardRoll_every_paragraph (.readCA_746 (⟨.allocation, ⟨2025, 5, 15⟩, (.cons ⟨2025, 5, 15⟩ []), none, true, ⟨2025, 5, 15⟩, true, true, 125, none, true⟩))
  | .readCA_829 => interpretationOf library enactBoardRollCode enactBoardRollPlan
      .enactBoardRoll .enactBoardRoll enactBoardRoll_every_paragraph ((let (x1,x2,x3) : Bool × Bool × Bool := (true, (true, true)); .readCA_829 x1 x2 x3))
  | .readCA_862 => interpretationOf library enactBoardRollCode enactBoardRollPlan
      .enactBoardRoll .enactBoardRoll enactBoardRoll_every_paragraph (.readCA_862 (⟨.reporting, 125, 5, 125, true, 125, 125, true, true⟩))
  | .readCA_866 => interpretationOf library enactBoardRollCode enactBoardRollPlan
      .enactBoardRoll .enactBoardRoll enactBoardRoll_every_paragraph ((let (x1,x2) : Nat × TaxLaw.BoardRoll.ErrorBasis := (125, .boardNonValue); .readCA_866 x1 x2))
  | .readCA_24357_3 => interpretationOf library enactCharityCode enactCharityPlan
      .enactCharity .enactCharity enactCharity_every_paragraph (.readCA_24357_3 ((125, (125, none))))
  | .readCA_24357_6 => interpretationOf library enactCharityCode enactCharityPlan
      .enactCharity .enactCharity enactCharity_every_paragraph (.readCA_24357_6 ((true, (true, false))))
  | .readUS_4959 => interpretationOf library enactCharityDutyCode enactCharityDutyPlan
      .enactCharityDuty .enactCharityDuty enactCharityDuty_every_paragraph (.readUS_4959 ((.cons ⟨false, none, true, false⟩ [])))
  | .readUS_9001 => interpretationOf library enactCheckoffCode enactCheckoffPlan
      .enactCheckoff .enactCheckoff enactCheckoff_every_paragraph (.readUS_9001 (.unit))
  | .readUS_9031 => interpretationOf library enactCheckoffCode enactCheckoffPlan
      .enactCheckoff .enactCheckoff enactCheckoff_every_paragraph (.readUS_9031 (.unit))
  | .readCA_203_5 => interpretationOf library enactCivicPropertyCode enactCivicPropertyPlan
      .enactCivicProperty .enactCivicProperty enactCivicProperty_every_paragraph (.readCA_203_5 (true))
  | .readCA_208 => interpretationOf library enactCivicPropertyCode enactCivicPropertyPlan
      .enactCivicProperty .enactCivicProperty enactCivicProperty_every_paragraph (.readCA_208 (true))
  | .readCA_235 => interpretationOf library enactCivicPropertyCode enactCivicPropertyPlan
      .enactCivicProperty .enactCivicProperty enactCivicProperty_every_paragraph ((let (x1,x2) : Bool × Bool := (true, true); .readCA_235 x1 x2))
  | .readCA_23303 => interpretationOf library enactCompanyLifeCode enactCompanyLifePlan
      .enactCompanyLife .enactCompanyLife enactCompanyLife_every_paragraph (.readCA_23303 ((true, true)))
  | .readCA_23304_5 => interpretationOf library enactCompanyLifeCode enactCompanyLifePlan
      .enactCompanyLife .enactCompanyLife enactCompanyLife_every_paragraph (.readCA_23304_5 ((⟨true, ⟨2025, 5, 15⟩, (.ordinary true), true, false⟩, ⟨true, true, true, true, true⟩)))
  | .readCA_23305b => interpretationOf library enactCompanyLifeCode enactCompanyLifePlan
      .enactCompanyLife .enactCompanyLife enactCompanyLife_every_paragraph (.readCA_23305b ((true, (true, true))))
  | .readCA_23364 => interpretationOf library enactCompanyLifeCode enactCompanyLifePlan
      .enactCompanyLife .enactCompanyLife enactCompanyLife_every_paragraph (.readCA_23364 ((⟨true, (.cons (.cons ⟨125, 125, 125, true, true⟩ []) []), (.cons ⟨125, 125, 125, true, true⟩ []), true, true, 125, 82000, (.cons 82000 [])⟩, ⟨125, 125, 125, true, true, true⟩)))
  | .readCA_23364a => interpretationOf library enactCompanyLifeCode enactCompanyLifePlan
      .enactCompanyLife .enactCompanyLife enactCompanyLife_every_paragraph (.readCA_23364a ((⟨true, (.cons (.cons ⟨125, 125, 125, true, true⟩ []) []), (.cons ⟨125, 125, 125, true, true⟩ []), true, true, 125, 82000, (.cons 82000 [])⟩, ⟨2025, 5, 15⟩)))

def catalog : List Code := [
  .readCA_17555, .readCA_17556, .readCA_24661_4, .readCA_24668_1, .readCA_24673,
  .readCA_24679, .readUS_8001, .readUS_8003, .readUS_9500, .readUS_9601,
  .readUS_5202, .readUS_5212, .readUS_5213, .readUS_5231, .readUS_5235,
  .readUS_5236, .readUS_5241, .readUS_5242, .readUS_5243, .readUS_5274,
  .readUS_5313, .readUS_5352, .readUS_5353, .readUS_5354, .readUS_5355,
  .readUS_5356, .readUS_5357, .readUS_5361, .readUS_5363, .readUS_5364,
  .readUS_5365, .readUS_5366, .readUS_5367, .readUS_5369, .readUS_5371,
  .readUS_5372, .readUS_5381, .readUS_5391, .readUS_5413, .readUS_5416,
  .readUS_5417, .readUS_5501, .readUS_5503, .readUS_5552, .readUS_5554,
  .readUS_5556, .readUS_5559, .readUS_5560, .readUS_5561, .readUS_5562,
  .readUS_5602, .readUS_5605, .readUS_5606, .readUS_5610, .readUS_5611,
  .readUS_5614, .readUS_5662, .readUS_5671, .readUS_5672, .readUS_5673,
  .readUS_5682, .readUS_5683, .readUS_5687, .readUS_5216, .readUS_5512,
  .readUS_5558, .readUS_5663, .readCA_100_01, .readCA_100_3_RTC100_3_199411673, .readCA_100_3_RTC100_3_19976351,
  .readCA_97_38, .readCA_23455_5, .readCA_1151, .readCA_982, .readCA_985,
  .readCA_18151_5, .readCA_18151_9, .readCA_18154, .readCA_18155_5, .readCA_18155_6,
  .readCA_18177, .readCA_18181, .readCA_50, .readCA_71, .readCA_2501,
  .readCA_2506, .readCA_2509_1, .readCA_2631, .readCA_2781, .readCA_2782,
  .readCA_2827, .readCA_2859, .readCA_723_1, .readCA_731, .readCA_732,
  .readCA_745, .readCA_746, .readCA_829, .readCA_862, .readCA_866,
  .readCA_24357_3, .readCA_24357_6, .readUS_4959, .readUS_9001, .readUS_9031,
  .readCA_203_5, .readCA_208, .readCA_235, .readCA_23303, .readCA_23304_5,
  .readCA_23305b, .readCA_23364, .readCA_23364a]
end TaxLaw.SectionDecisionsLaw
