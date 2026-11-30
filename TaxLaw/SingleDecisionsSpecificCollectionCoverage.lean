import TaxLaw.SingleDecisionsSpecificCollectionRules
namespace TaxLaw.SingleDecisionsSpecificCollectionLaw
open Lean
open TaxLaw.SingleDecisionsLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def specificCollectionCode : SpecificCollectionTest → Code
  | .byCA_60546 .. => .byCA_60546
  | .byCA_8127 .. => .byCA_8127
  | .byCA_8150 .. => .byCA_8150
  | .byCA_9174 .. => .byCA_9174
  | .byCA_11522 .. => .byCA_11522
  | .byCA_38562 .. => .byCA_38562

theorem specificCollection_every_paragraph (x : SpecificCollectionTest) :
    coveredRows (specificCollectionPlan x) (specificCollectionCode x).words ∧
    consequence ⟨specificCollectionCode x,some true,.specificCollection x⟩ = .effect (.specificCollection (decidePlan (specificCollectionPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def specificEqualizationCode : SpecificEqualizationTest → Code
  | .byCA_1609_8 .. => .byCA_1609_8
  | .byCA_1752_1 .. => .byCA_1752_1
  | .byCA_1815 .. => .byCA_1815
  | .byCA_2134 .. => .byCA_2134

theorem specificEqualization_every_paragraph (x : SpecificEqualizationTest) :
    coveredRows (specificEqualizationPlan x) (specificEqualizationCode x).words ∧
    consequence ⟨specificEqualizationCode x,some true,.specificEqualization x⟩ = .effect (.specificEqualization (decidePlan (specificEqualizationPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def specificEstateCode : SpecificEstateTest → Code
  | .byCA_13411 .. => .byCA_13411
  | .byCA_13502 .. => .byCA_13502
  | .byCA_13517 .. => .byCA_13517
  | .byCA_13531 .. => .byCA_13531
  | .byCA_13534 .. => .byCA_13534
  | .byCA_13560 .. => .byCA_13560
  | .byCA_13561 .. => .byCA_13561
  | .byCA_13562 .. => .byCA_13562
  | .byCA_13601 .. => .byCA_13601
  | .byCA_13615 .. => .byCA_13615
  | .byCA_13620 .. => .byCA_13620
  | .byCA_13622 .. => .byCA_13622
  | .byCA_13680 .. => .byCA_13680
  | .byCA_13810 .. => .byCA_13810
  | .byCA_13820_7 .. => .byCA_13820_7
  | .byCA_13820_9 .. => .byCA_13820_9
  | .byCA_13820 .. => .byCA_13820
  | .byCA_13830_13 .. => .byCA_13830_13
  | .byCA_13830_1 .. => .byCA_13830_1
  | .byCA_13830_3 .. => .byCA_13830_3
  | .byCA_13830_4 .. => .byCA_13830_4
  | .byCA_13830_8 .. => .byCA_13830_8
  | .byCA_14000 .. => .byCA_14000
  | .byCA_14001 .. => .byCA_14001
  | .byCA_14002 .. => .byCA_14002

theorem specificEstate_every_paragraph (x : SpecificEstateTest) :
    coveredRows (specificEstatePlan x) (specificEstateCode x).words ∧
    consequence ⟨specificEstateCode x,some true,.specificEstate x⟩ = .effect (.specificEstate (decidePlan (specificEstatePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def specificEstateFromCA_16702Code : SpecificEstateFromCA_16702Test → Code
  | .byCA_16702 .. => .byCA_16702
  | .byCA_16731 .. => .byCA_16731
  | .byCA_16750 .. => .byCA_16750
  | .byCA_16800 .. => .byCA_16800
  | .byCA_16810 .. => .byCA_16810
  | .byCA_16820 .. => .byCA_16820
  | .byCA_16830 .. => .byCA_16830
  | .byCA_16850 .. => .byCA_16850
  | .byCA_16851 .. => .byCA_16851
  | .byCA_16860 .. => .byCA_16860
  | .byCA_16861 .. => .byCA_16861
  | .byCA_16880 .. => .byCA_16880
  | .byCA_16881 .. => .byCA_16881
  | .byUS_2054 .. => .byUS_2054
  | .byUS_2208 .. => .byUS_2208
  | .byUS_2209 .. => .byUS_2209

theorem specificEstateFromCA_16702_every_paragraph (x : SpecificEstateFromCA_16702Test) :
    coveredRows (specificEstateFromCA_16702Plan x) (specificEstateFromCA_16702Code x).words ∧
    consequence ⟨specificEstateFromCA_16702Code x,some true,.specificEstateFromCA_16702 x⟩ = .effect (.specificEstateFromCA_16702 (decidePlan (specificEstateFromCA_16702Plan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def specificExcisesCode : SpecificExcisesTest → Code
  | .byCA_30212 .. => .byCA_30212
  | .byCA_38401 .. => .byCA_38401
  | .byCA_40051 .. => .byCA_40051
  | .byCA_40053 .. => .byCA_40053
  | .byCA_60362 .. => .byCA_60362
  | .byCA_7728 .. => .byCA_7728
  | .byCA_8751 .. => .byCA_8751
  | .byUS_4403 .. => .byUS_4403
  | .byUS_4904 .. => .byUS_4904

theorem specificExcises_every_paragraph (x : SpecificExcisesTest) :
    coveredRows (specificExcisesPlan x) (specificExcisesCode x).words ∧
    consequence ⟨specificExcisesCode x,some true,.specificExcises x⟩ = .effect (.specificExcises (decidePlan (specificExcisesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def specificFuelCode : SpecificFuelTest → Code
  | .byCA_60062 .. => .byCA_60062
  | .byCA_60103 .. => .byCA_60103
  | .byCA_60112 .. => .byCA_60112
  | .byCA_60113 .. => .byCA_60113
  | .byCA_60653 .. => .byCA_60653
  | .byCA_8620 .. => .byCA_8620
  | .byCA_8621 .. => .byCA_8621
  | .byCA_9304 .. => .byCA_9304

theorem specificFuel_every_paragraph (x : SpecificFuelTest) :
    coveredRows (specificFuelPlan x) (specificFuelCode x).words ∧
    consequence ⟨specificFuelCode x,some true,.specificFuel x⟩ = .effect (.specificFuel (decidePlan (specificFuelPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def specificIncomeCode : SpecificIncomeTest → Code
  | .byCA_24637 .. => .byCA_24637
  | .byCA_24675 .. => .byCA_24675
  | .byCA_24725 .. => .byCA_24725
  | .byUS_482 .. => .byUS_482
  | .byCA_19004 .. => .byCA_19004
  | .byUS_6165 .. => .byUS_6165
  | .byUS_6657 .. => .byUS_6657
  | .byCA_23301_5 .. => .byCA_23301_5
  | .byCA_23301_6 .. => .byCA_23301_6
  | .byCA_23305_2 .. => .byCA_23305_2
  | .byCA_23305 .. => .byCA_23305
  | .byCA_23305a .. => .byCA_23305a
  | .byCA_23362 .. => .byCA_23362
  | .byCA_23363 .. => .byCA_23363
  | .byCA_18037 .. => .byCA_18037
  | .byCA_24309 .. => .byCA_24309
  | .byCA_24948 .. => .byCA_24948
  | .byCA_24949_3 .. => .byCA_24949_3
  | .byCA_24949 .. => .byCA_24949
  | .byCA_24961 .. => .byCA_24961
  | .byCA_24990_7 .. => .byCA_24990_7
  | .byUS_109 .. => .byUS_109
  | .byCA_17278_5 .. => .byCA_17278_5
  | .byCA_24351 .. => .byCA_24351
  | .byCA_24354 .. => .byCA_24354

theorem specificIncome_every_paragraph (x : SpecificIncomeTest) :
    coveredRows (specificIncomePlan x) (specificIncomeCode x).words ∧
    consequence ⟨specificIncomeCode x,some true,.specificIncome x⟩ = .effect (.specificIncome (decidePlan (specificIncomePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def specificIncomeFromCA_25102Code : SpecificIncomeFromCA_25102Test → Code
  | .byCA_25102 .. => .byCA_25102
  | .byCA_25103 .. => .byCA_25103
  | .byCA_25104 .. => .byCA_25104
  | .byCA_25116 .. => .byCA_25116
  | .byCA_25126 .. => .byCA_25126
  | .byCA_25129 .. => .byCA_25129
  | .byCA_25130 .. => .byCA_25130
  | .byCA_25131 .. => .byCA_25131
  | .byCA_17510 .. => .byCA_17510
  | .byCA_218_5 .. => .byCA_218_5
  | .byCA_17631 .. => .byCA_17631
  | .byCA_17632 .. => .byCA_17632
  | .byCA_17636 .. => .byCA_17636
  | .byCA_17638 .. => .byCA_17638
  | .byCA_23701b .. => .byCA_23701b
  | .byCA_23701c .. => .byCA_23701c
  | .byCA_23701e .. => .byCA_23701e
  | .byCA_23701g .. => .byCA_23701g
  | .byCA_23701i .. => .byCA_23701i
  | .byCA_23701j .. => .byCA_23701j
  | .byCA_23701k .. => .byCA_23701k
  | .byCA_23701p .. => .byCA_23701p
  | .byCA_23701w .. => .byCA_23701w
  | .byCA_23701z .. => .byCA_23701z
  | .byCA_23736_2 .. => .byCA_23736_2

theorem specificIncomeFromCA_25102_every_paragraph (x : SpecificIncomeFromCA_25102Test) :
    coveredRows (specificIncomeFromCA_25102Plan x) (specificIncomeFromCA_25102Code x).words ∧
    consequence ⟨specificIncomeFromCA_25102Code x,some true,.specificIncomeFromCA_25102 x⟩ = .effect (.specificIncomeFromCA_25102 (decidePlan (specificIncomeFromCA_25102Plan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .byCA_60546 => interpretationOf library specificCollectionCode specificCollectionPlan
      .specificCollection .specificCollection specificCollection_every_paragraph (.byCA_60546 (⟨true, 125, 125, 125, 125⟩))
  | .byCA_8127 => interpretationOf library specificCollectionCode specificCollectionPlan
      .specificCollection .specificCollection specificCollection_every_paragraph (.byCA_8127 (⟨125, 125, 125, 125, true⟩))
  | .byCA_8150 => interpretationOf library specificCollectionCode specificCollectionPlan
      .specificCollection .specificCollection specificCollection_every_paragraph (.byCA_8150 (⟨true, 125, 125, 125, 125⟩))
  | .byCA_9174 => interpretationOf library specificCollectionCode specificCollectionPlan
      .specificCollection .specificCollection specificCollection_every_paragraph (.byCA_9174 (⟨true, 125, 125, 125, 125⟩))
  | .byCA_11522 => interpretationOf library specificCollectionCode specificCollectionPlan
      .specificCollection .specificCollection specificCollection_every_paragraph (.byCA_11522 (⟨true, 125, 125, ⟨2025, 5, 15⟩, none, none, none, none, none, ⟨2025, 5, 15⟩, false⟩))
  | .byCA_38562 => interpretationOf library specificCollectionCode specificCollectionPlan
      .specificCollection .specificCollection specificCollection_every_paragraph (.byCA_38562 (⟨true, 125, 125, ⟨2025, 5, 15⟩, none, none, none, none, none, ⟨2025, 5, 15⟩, false⟩))
  | .byCA_1609_8 => interpretationOf library specificEqualizationCode specificEqualizationPlan
      .specificEqualization .specificEqualization specificEqualization_every_paragraph (.byCA_1609_8 (⟨92, true, true, true, true, true, true, true, true⟩))
  | .byCA_1752_1 => interpretationOf library specificEqualizationCode specificEqualizationPlan
      .specificEqualization .specificEqualization specificEqualization_every_paragraph (.byCA_1752_1 ((.cons 125 [])))
  | .byCA_1815 => interpretationOf library specificEqualizationCode specificEqualizationPlan
      .specificEqualization .specificEqualization specificEqualization_every_paragraph (.byCA_1815 (⟨92, true, true, true, true, true, true, true, true⟩))
  | .byCA_2134 => interpretationOf library specificEqualizationCode specificEqualizationPlan
      .specificEqualization .specificEqualization specificEqualization_every_paragraph (.byCA_2134 (⟨false, true, true, (.cons 3 []), 125, 125, true⟩))
  | .byCA_13411 => interpretationOf library specificEstateCode specificEstatePlan
      .specificEstate .specificEstate specificEstate_every_paragraph (.byCA_13411 (⟨⟨2025, 5, 15⟩, 125, 125, 125, 125, 125⟩))
  | .byCA_13502 => interpretationOf library specificEstateCode specificEstatePlan
      .specificEstate .specificEstate specificEstate_every_paragraph (.byCA_13502 (⟨⟨2000, 4, 28⟩, true, true, ⟨2026, 12, 31⟩, (.some ⟨2025, 9, 1⟩), 1⟩))
  | .byCA_13517 => interpretationOf library specificEstateCode specificEstatePlan
      .specificEstate .specificEstate specificEstate_every_paragraph (.byCA_13517 (⟨⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, none, false, none, none, ⟨2025, 5, 15⟩, 125, 125⟩))
  | .byCA_13531 => interpretationOf library specificEstateCode specificEstatePlan
      .specificEstate .specificEstate specificEstate_every_paragraph (.byCA_13531 (⟨⟨2025, 5, 15⟩, true, true, ⟨2025, 5, 15⟩, none, 125⟩))
  | .byCA_13534 => interpretationOf library specificEstateCode specificEstatePlan
      .specificEstate .specificEstate specificEstate_every_paragraph (.byCA_13534 (⟨⟨2025, 5, 15⟩, true, true, ⟨2025, 5, 15⟩, none, 125⟩))
  | .byCA_13560 => interpretationOf library specificEstateCode specificEstatePlan
      .specificEstate .specificEstate specificEstate_every_paragraph (.byCA_13560 (⟨⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, none, none, none, none, 125, true, true⟩))
  | .byCA_13561 => interpretationOf library specificEstateCode specificEstatePlan
      .specificEstate .specificEstate specificEstate_every_paragraph (.byCA_13561 (⟨⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, none, none, none, none, 125, true, true⟩))
  | .byCA_13562 => interpretationOf library specificEstateCode specificEstatePlan
      .specificEstate .specificEstate specificEstate_every_paragraph (.byCA_13562 (⟨⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, (.some ⟨2025, 5, 15⟩), (.some ⟨2025, 5, 15⟩), (.some ⟨2025, 5, 15⟩), (.some ⟨2025, 5, 15⟩), 125, true, true⟩))
  | .byCA_13601 => interpretationOf library specificEstateCode specificEstatePlan
      .specificEstate .specificEstate specificEstate_every_paragraph (.byCA_13601 (⟨⟨2024, 9, 1⟩, ⟨1980, 7, 8⟩, (.some ⟨2026, 12, 31⟩), (.some ⟨2025, 1, 16⟩), true, (.some ⟨1980, 7, 8⟩), true, true, true, true, ⟨2026, 12, 31⟩, .unchanged, true, true, true⟩))
  | .byCA_13615 => interpretationOf library specificEstateCode specificEstatePlan
      .specificEstate .specificEstate specificEstate_every_paragraph (.byCA_13615 (⟨⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, none, none, true, none, true, true, true, true, ⟨2025, 5, 15⟩, .unchanged, true, true, true⟩))
  | .byCA_13620 => interpretationOf library specificEstateCode specificEstatePlan
      .specificEstate .specificEstate specificEstate_every_paragraph (.byCA_13620 (⟨⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, none, none, true, none, true, true, true, true, ⟨2025, 5, 15⟩, .unchanged, true, true, true⟩))
  | .byCA_13622 => interpretationOf library specificEstateCode specificEstatePlan
      .specificEstate .specificEstate specificEstate_every_paragraph (.byCA_13622 (⟨⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, none, none, true, none, true, true, true, true, ⟨2025, 5, 15⟩, .unchanged, true, true, true⟩))
  | .byCA_13680 => interpretationOf library specificEstateCode specificEstatePlan
      .specificEstate .specificEstate specificEstate_every_paragraph (.byCA_13680 (⟨⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, none, none, true, none, true, true, true, true, ⟨2025, 5, 15⟩, .unchanged, true, true, true⟩))
  | .byCA_13810 => interpretationOf library specificEstateCode specificEstatePlan
      .specificEstate .specificEstate specificEstate_every_paragraph (.byCA_13810 (⟨⟨true, 1, true, true⟩, true, 1, (.cons 1 []), none, none, 1⟩))
  | .byCA_13820_7 => interpretationOf library specificEstateCode specificEstatePlan
      .specificEstate .specificEstate specificEstate_every_paragraph (.byCA_13820_7 (⟨⟨true, 1, true, true⟩, true, 1, (.cons 1 []), none, none, 1⟩))
  | .byCA_13820_9 => interpretationOf library specificEstateCode specificEstatePlan
      .specificEstate .specificEstate specificEstate_every_paragraph (.byCA_13820_9 (⟨true, 125, true, true⟩))
  | .byCA_13820 => interpretationOf library specificEstateCode specificEstatePlan
      .specificEstate .specificEstate specificEstate_every_paragraph (.byCA_13820 (⟨⟨true, 125, true, true⟩, true, 125, 125⟩))
  | .byCA_13830_13 => interpretationOf library specificEstateCode specificEstatePlan
      .specificEstate .specificEstate specificEstate_every_paragraph (.byCA_13830_13 (⟨true, 125, true, true⟩))
  | .byCA_13830_1 => interpretationOf library specificEstateCode specificEstatePlan
      .specificEstate .specificEstate specificEstate_every_paragraph (.byCA_13830_1 (⟨⟨true, 125, true, true⟩, true, none, 92, none, ⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, true, true, none, none⟩))
  | .byCA_13830_3 => interpretationOf library specificEstateCode specificEstatePlan
      .specificEstate .specificEstate specificEstate_every_paragraph (.byCA_13830_3 (⟨⟨true, 125, true, true⟩, true, none, 92, none, ⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, true, true, none, none⟩))
  | .byCA_13830_4 => interpretationOf library specificEstateCode specificEstatePlan
      .specificEstate .specificEstate specificEstate_every_paragraph (.byCA_13830_4 (⟨⟨true, 10, true, true⟩, true, none, 2025, none, ⟨2019, 3, 12⟩, ⟨2027, 7, 1⟩, false, false, none, none⟩))
  | .byCA_13830_8 => interpretationOf library specificEstateCode specificEstatePlan
      .specificEstate .specificEstate specificEstate_every_paragraph (.byCA_13830_8 (⟨⟨true, 10, true, true⟩, true, none, 2025, none, ⟨2019, 3, 12⟩, ⟨2027, 7, 1⟩, false, false, none, none⟩))
  | .byCA_14000 => interpretationOf library specificEstateCode specificEstatePlan
      .specificEstate .specificEstate specificEstate_every_paragraph (.byCA_14000 (⟨(.some 3), (.some 125), (.cons 3 []), (.cons 3 []), (.cons 125 [])⟩))
  | .byCA_14001 => interpretationOf library specificEstateCode specificEstatePlan
      .specificEstate .specificEstate specificEstate_every_paragraph (.byCA_14001 (⟨none, (.some 7), (.cons 7 []), (.cons 3 []), (.cons 7 [])⟩))
  | .byCA_14002 => interpretationOf library specificEstateCode specificEstatePlan
      .specificEstate .specificEstate specificEstate_every_paragraph (.byCA_14002 (⟨none, none, (.cons 3 []), (.cons 3 []), (.cons 125 [])⟩))
  | .byCA_16702 => interpretationOf library specificEstateFromCA_16702Code specificEstateFromCA_16702Plan
      .specificEstateFromCA_16702 .specificEstateFromCA_16702 specificEstateFromCA_16702_every_paragraph (.byCA_16702 (⟨⟨2025, 5, 15⟩, true, true, true, 125, 125, 125⟩))
  | .byCA_16731 => interpretationOf library specificEstateFromCA_16702Code specificEstateFromCA_16702Plan
      .specificEstateFromCA_16702 .specificEstateFromCA_16702 specificEstateFromCA_16702_every_paragraph (.byCA_16731 (⟨⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, none, false, none, none, ⟨2025, 5, 15⟩, 125, 125⟩))
  | .byCA_16750 => interpretationOf library specificEstateFromCA_16702Code specificEstateFromCA_16702Plan
      .specificEstateFromCA_16702 .specificEstateFromCA_16702 specificEstateFromCA_16702_every_paragraph (.byCA_16750 (.distribution))
  | .byCA_16800 => interpretationOf library specificEstateFromCA_16702Code specificEstateFromCA_16702Plan
      .specificEstateFromCA_16702 .specificEstateFromCA_16702 specificEstateFromCA_16702_every_paragraph (.byCA_16800 (⟨⟨2024, 9, 1⟩, ⟨1980, 7, 8⟩, (.some ⟨2026, 12, 31⟩), (.some ⟨2025, 1, 16⟩), true, (.some ⟨1980, 7, 8⟩), true, true, true, true, ⟨2026, 12, 31⟩, .unchanged, true, true, true⟩))
  | .byCA_16810 => interpretationOf library specificEstateFromCA_16702Code specificEstateFromCA_16702Plan
      .specificEstateFromCA_16702 .specificEstateFromCA_16702 specificEstateFromCA_16702_every_paragraph (.byCA_16810 (⟨⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, none, none, true, none, true, true, true, true, ⟨2025, 5, 15⟩, .unchanged, true, true, true⟩))
  | .byCA_16820 => interpretationOf library specificEstateFromCA_16702Code specificEstateFromCA_16702Plan
      .specificEstateFromCA_16702 .specificEstateFromCA_16702 specificEstateFromCA_16702_every_paragraph (.byCA_16820 (⟨⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, none, none, true, none, true, true, true, true, ⟨2025, 5, 15⟩, .unchanged, true, true, true⟩))
  | .byCA_16830 => interpretationOf library specificEstateFromCA_16702Code specificEstateFromCA_16702Plan
      .specificEstateFromCA_16702 .specificEstateFromCA_16702 specificEstateFromCA_16702_every_paragraph (.byCA_16830 (⟨⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, none, none, true, none, true, true, true, true, ⟨2025, 5, 15⟩, .unchanged, true, true, true⟩))
  | .byCA_16850 => interpretationOf library specificEstateFromCA_16702Code specificEstateFromCA_16702Plan
      .specificEstateFromCA_16702 .specificEstateFromCA_16702 specificEstateFromCA_16702_every_paragraph (.byCA_16850 (⟨⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, none, none, none, none, 125, true, true⟩))
  | .byCA_16851 => interpretationOf library specificEstateFromCA_16702Code specificEstateFromCA_16702Plan
      .specificEstateFromCA_16702 .specificEstateFromCA_16702 specificEstateFromCA_16702_every_paragraph (.byCA_16851 (⟨⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, none, none, none, none, 125, true, true⟩))
  | .byCA_16860 => interpretationOf library specificEstateFromCA_16702Code specificEstateFromCA_16702Plan
      .specificEstateFromCA_16702 .specificEstateFromCA_16702 specificEstateFromCA_16702_every_paragraph (.byCA_16860 (⟨⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, none, none, none, none, 125, true, true⟩))
  | .byCA_16861 => interpretationOf library specificEstateFromCA_16702Code specificEstateFromCA_16702Plan
      .specificEstateFromCA_16702 .specificEstateFromCA_16702 specificEstateFromCA_16702_every_paragraph (.byCA_16861 (⟨⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, (.some ⟨2025, 5, 15⟩), (.some ⟨2025, 5, 15⟩), (.some ⟨2025, 5, 15⟩), (.some ⟨2025, 5, 15⟩), 125, true, true⟩))
  | .byCA_16880 => interpretationOf library specificEstateFromCA_16702Code specificEstateFromCA_16702Plan
      .specificEstateFromCA_16702 .specificEstateFromCA_16702 specificEstateFromCA_16702_every_paragraph (.byCA_16880 (⟨(.some 3), (.some 125), (.cons 3 []), (.cons 3 []), (.cons 125 [])⟩))
  | .byCA_16881 => interpretationOf library specificEstateFromCA_16702Code specificEstateFromCA_16702Plan
      .specificEstateFromCA_16702 .specificEstateFromCA_16702 specificEstateFromCA_16702_every_paragraph (.byCA_16881 (⟨none, none, (.cons 3 []), (.cons 3 []), (.cons 125 [])⟩))
  | .byUS_2054 => interpretationOf library specificEstateFromCA_16702Code specificEstateFromCA_16702Plan
      .specificEstateFromCA_16702 .specificEstateFromCA_16702 specificEstateFromCA_16702_every_paragraph (.byUS_2054 (⟨true, false, 125, 125⟩))
  | .byUS_2208 => interpretationOf library specificEstateFromCA_16702Code specificEstateFromCA_16702Plan
      .specificEstateFromCA_16702 .specificEstateFromCA_16702 specificEstateFromCA_16702_every_paragraph (.byUS_2208 (⟨true, true, true⟩))
  | .byUS_2209 => interpretationOf library specificEstateFromCA_16702Code specificEstateFromCA_16702Plan
      .specificEstateFromCA_16702 .specificEstateFromCA_16702 specificEstateFromCA_16702_every_paragraph (.byUS_2209 (⟨true, true, true⟩))
  | .byCA_30212 => interpretationOf library specificExcisesCode specificExcisesPlan
      .specificExcises .specificExcises specificExcises_every_paragraph (.byCA_30212 (⟨125, 125, 125⟩))
  | .byCA_38401 => interpretationOf library specificExcisesCode specificExcisesPlan
      .specificExcises .specificExcises specificExcises_every_paragraph (.byCA_38401 (⟨2025, 5, 15⟩))
  | .byCA_40051 => interpretationOf library specificExcisesCode specificExcisesPlan
      .specificExcises .specificExcises specificExcises_every_paragraph (.byCA_40051 (⟨2025, 5, 15⟩))
  | .byCA_40053 => interpretationOf library specificExcisesCode specificExcisesPlan
      .specificExcises .specificExcises specificExcises_every_paragraph (.byCA_40053 (true))
  | .byCA_60362 => interpretationOf library specificExcisesCode specificExcisesPlan
      .specificExcises .specificExcises specificExcises_every_paragraph (.byCA_60362 (⟨125, 125, 125⟩))
  | .byCA_7728 => interpretationOf library specificExcisesCode specificExcisesPlan
      .specificExcises .specificExcises specificExcises_every_paragraph (.byCA_7728 (⟨125, 125, 125⟩))
  | .byCA_8751 => interpretationOf library specificExcisesCode specificExcisesPlan
      .specificExcises .specificExcises specificExcises_every_paragraph (.byCA_8751 (⟨2025, 5, 15⟩))
  | .byUS_4403 => interpretationOf library specificExcisesCode specificExcisesPlan
      .specificExcises .specificExcises specificExcises_every_paragraph (.byUS_4403 (⟨.sportsPoolForProfit, true, false, true, true, true, 125, 125⟩))
  | .byUS_4904 => interpretationOf library specificExcisesCode specificExcisesPlan
      .specificExcises .specificExcises specificExcises_every_paragraph (.byUS_4904 ((.cons 125 [])))
  | .byCA_60062 => interpretationOf library specificFuelCode specificFuelPlan
      .specificFuel .specificFuel specificFuel_every_paragraph (.byCA_60062 (⟨true, true, true, true, true, true, true, 125, ⟨2025, 5, 15⟩⟩))
  | .byCA_60103 => interpretationOf library specificFuelCode specificFuelPlan
      .specificFuel .specificFuel specificFuel_every_paragraph (.byCA_60103 (⟨true, true, true, true, true, true, true⟩))
  | .byCA_60112 => interpretationOf library specificFuelCode specificFuelPlan
      .specificFuel .specificFuel specificFuel_every_paragraph (.byCA_60112 (⟨true, 125, true, 125, 125, true, true⟩))
  | .byCA_60113 => interpretationOf library specificFuelCode specificFuelPlan
      .specificFuel .specificFuel specificFuel_every_paragraph (.byCA_60113 (⟨true, 125, true, 125, 125, true, true⟩))
  | .byCA_60653 => interpretationOf library specificFuelCode specificFuelPlan
      .specificFuel .specificFuel specificFuel_every_paragraph (.byCA_60653 (⟨2025, 5, 15⟩))
  | .byCA_8620 => interpretationOf library specificFuelCode specificFuelPlan
      .specificFuel .specificFuel specificFuel_every_paragraph (.byCA_8620 (⟨true, 125, true, 125, 125, true, true⟩))
  | .byCA_8621 => interpretationOf library specificFuelCode specificFuelPlan
      .specificFuel .specificFuel specificFuel_every_paragraph (.byCA_8621 (⟨true, 125, true, 125, 125, true, true⟩))
  | .byCA_9304 => interpretationOf library specificFuelCode specificFuelPlan
      .specificFuel .specificFuel specificFuel_every_paragraph (.byCA_9304 (⟨2025, 5, 15⟩))
  | .byCA_24637 => interpretationOf library specificIncomeCode specificIncomePlan
      .specificIncome .specificIncome specificIncome_every_paragraph (.byCA_24637 (⟨.partner, 5, 5, none, true, true, true, true⟩))
  | .byCA_24675 => interpretationOf library specificIncomeCode specificIncomePlan
      .specificIncome .specificIncome specificIncome_every_paragraph (.byCA_24675 (⟨⟨.patent, true, true, true, true, false, 20250307, 20250402, 20251231, 120000, 120000, 0⟩, (.cons ⟨2023, 12, 60000, 4600⟩ (.cons ⟨2024, 12, 60000, 4700⟩ [])), 10608, true⟩))
  | .byCA_24725 => interpretationOf library specificIncomeCode specificIncomePlan
      .specificIncome .specificIncome specificIncome_every_paragraph (.byCA_24725 (⟨125, true, true, true, true, false⟩))
  | .byUS_482 => interpretationOf library specificIncomeCode specificIncomePlan
      .specificIncome .specificIncome specificIncome_every_paragraph (.byUS_482 (⟨125, true, true, true, true, true⟩))
  | .byCA_19004 => interpretationOf library specificIncomeCode specificIncomePlan
      .specificIncome .specificIncome specificIncome_every_paragraph (.byCA_19004 ((⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩)))
  | .byUS_6165 => interpretationOf library specificIncomeCode specificIncomePlan
      .specificIncome .specificIncome specificIncome_every_paragraph (.byUS_6165 ((true, 125)))
  | .byUS_6657 => interpretationOf library specificIncomeCode specificIncomePlan
      .specificIncome .specificIncome specificIncome_every_paragraph (.byUS_6657 (⟨true, true, true, 125⟩))
  | .byCA_23301_5 => interpretationOf library specificIncomeCode specificIncomePlan
      .specificIncome .specificIncome specificIncome_every_paragraph (.byCA_23301_5 (⟨⟨.other, true, true⟩, .missingRequiredReturn, false, none, none⟩))
  | .byCA_23301_6 => interpretationOf library specificIncomeCode specificIncomePlan
      .specificIncome .specificIncome specificIncome_every_paragraph (.byCA_23301_6 (⟨.taxableCorporation, false, false⟩))
  | .byCA_23305_2 => interpretationOf library specificIncomeCode specificIncomePlan
      .specificIncome .specificIncome specificIncome_every_paragraph (.byCA_23305_2 (⟨true, true, true, true, true, none, true⟩))
  | .byCA_23305 => interpretationOf library specificIncomeCode specificIncomePlan
      .specificIncome .specificIncome specificIncome_every_paragraph (.byCA_23305 (⟨true, true, true, true, true, none, true⟩))
  | .byCA_23305a => interpretationOf library specificIncomeCode specificIncomePlan
      .specificIncome .specificIncome specificIncome_every_paragraph (.byCA_23305a (⟨true, true, true, true, true, none, true⟩))
  | .byCA_23362 => interpretationOf library specificIncomeCode specificIncomePlan
      .specificIncome .specificIncome specificIncome_every_paragraph (.byCA_23362 (⟨true, (.cons (.cons ⟨125, 125, 125, true, true⟩ []) []), (.cons ⟨125, 125, 125, true, true⟩ []), true, true, 125, 82000, (.cons 82000 [])⟩))
  | .byCA_23363 => interpretationOf library specificIncomeCode specificIncomePlan
      .specificIncome .specificIncome specificIncome_every_paragraph (.byCA_23363 (⟨true, (.cons (.cons ⟨125, 125, 125, true, true⟩ []) []), (.cons ⟨125, 125, 125, true, true⟩ []), true, true, 125, 82000, (.cons 82000 [])⟩))
  | .byCA_18037 => interpretationOf library specificIncomeCode specificIncomePlan
      .specificIncome .specificIncome specificIncome_every_paragraph (.byCA_18037 (⟨true, true, true, true, true, true⟩))
  | .byCA_24309 => interpretationOf library specificIncomeCode specificIncomePlan
      .specificIncome .specificIncome specificIncome_every_paragraph (.byCA_24309 (⟨true, 125, 125⟩))
  | .byCA_24948 => interpretationOf library specificIncomeCode specificIncomePlan
      .specificIncome .specificIncome specificIncome_every_paragraph (.byCA_24948 (.irrigationAcreageFederal))
  | .byCA_24949_3 => interpretationOf library specificIncomeCode specificIncomePlan
      .specificIncome .specificIncome specificIncome_every_paragraph (.byCA_24949_3 (⟨true, true, true, true, true⟩))
  | .byCA_24949 => interpretationOf library specificIncomeCode specificIncomePlan
      .specificIncome .specificIncome specificIncome_every_paragraph (.byCA_24949 (.livestockDisease))
  | .byCA_24961 => interpretationOf library specificIncomeCode specificIncomePlan
      .specificIncome .specificIncome specificIncome_every_paragraph (.byCA_24961 (⟨true, true, true, true, 2025⟩))
  | .byCA_24990_7 => interpretationOf library specificIncomeCode specificIncomePlan
      .specificIncome .specificIncome specificIncome_every_paragraph (.byCA_24990_7 ((20250101, 20250101)))
  | .byUS_109 => interpretationOf library specificIncomeCode specificIncomePlan
      .specificIncome .specificIncome specificIncome_every_paragraph (.byUS_109 (⟨true, 125, 125⟩))
  | .byCA_17278_5 => interpretationOf library specificIncomeCode specificIncomePlan
      .specificIncome .specificIncome specificIncome_every_paragraph (.byCA_17278_5 (⟨true, true, 125, true, true, true, true, 125⟩))
  | .byCA_24351 => interpretationOf library specificIncomeCode specificIncomePlan
      .specificIncome .specificIncome specificIncome_every_paragraph (.byCA_24351 (⟨true, true, none, 2025⟩))
  | .byCA_24354 => interpretationOf library specificIncomeCode specificIncomePlan
      .specificIncome .specificIncome specificIncome_every_paragraph (.byCA_24354 (⟨.lifeTenantRemainder, true, 125, 125⟩))
  | .byCA_25102 => interpretationOf library specificIncomeFromCA_25102Code specificIncomeFromCA_25102Plan
      .specificIncomeFromCA_25102 .specificIncomeFromCA_25102 specificIncomeFromCA_25102_every_paragraph (.byCA_25102 (⟨125, true, true, true, true, true⟩))
  | .byCA_25103 => interpretationOf library specificIncomeFromCA_25102Code specificIncomeFromCA_25102Plan
      .specificIncomeFromCA_25102 .specificIncomeFromCA_25102 specificIncomeFromCA_25102_every_paragraph (.byCA_25103 (⟨125, true, true, true, true, true⟩))
  | .byCA_25104 => interpretationOf library specificIncomeFromCA_25102Code specificIncomeFromCA_25102Plan
      .specificIncomeFromCA_25102 .specificIncomeFromCA_25102 specificIncomeFromCA_25102_every_paragraph (.byCA_25104 (⟨125, true, true, true, true, true⟩))
  | .byCA_25116 => interpretationOf library specificIncomeFromCA_25102Code specificIncomeFromCA_25102Plan
      .specificIncomeFromCA_25102 .specificIncomeFromCA_25102 specificIncomeFromCA_25102_every_paragraph (.byCA_25116 ((false, (none, 125))))
  | .byCA_25126 => interpretationOf library specificIncomeFromCA_25102Code specificIncomeFromCA_25102Plan
      .specificIncomeFromCA_25102 .specificIncomeFromCA_25102 specificIncomeFromCA_25102_every_paragraph (.byCA_25126 (⟨true, .portfolioInterestOrDividend, 125⟩))
  | .byCA_25129 => interpretationOf library specificIncomeFromCA_25102Code specificIncomeFromCA_25102Plan
      .specificIncomeFromCA_25102 .specificIncomeFromCA_25102 specificIncomeFromCA_25102_every_paragraph (.byCA_25129 (⟨true, 1, (.cons ⟨100, 1940⟩ [])⟩))
  | .byCA_25130 => interpretationOf library specificIncomeFromCA_25102Code specificIncomeFromCA_25102Plan
      .specificIncomeFromCA_25102 .specificIncomeFromCA_25102 specificIncomeFromCA_25102_every_paragraph (.byCA_25130 (⟨125, 125, 125⟩))
  | .byCA_25131 => interpretationOf library specificIncomeFromCA_25102Code specificIncomeFromCA_25102Plan
      .specificIncomeFromCA_25102 .specificIncomeFromCA_25102 specificIncomeFromCA_25102_every_paragraph (.byCA_25131 (⟨true, 1, (.cons ⟨100, 1940⟩ [])⟩))
  | .byCA_17510 => interpretationOf library specificIncomeFromCA_25102Code specificIncomeFromCA_25102Plan
      .specificIncomeFromCA_25102 .specificIncomeFromCA_25102 specificIncomeFromCA_25102_every_paragraph (.byCA_17510 (⟨true, false, 125, true, 125⟩))
  | .byCA_218_5 => interpretationOf library specificIncomeFromCA_25102Code specificIncomeFromCA_25102Plan
      .specificIncomeFromCA_25102 .specificIncomeFromCA_25102 specificIncomeFromCA_25102_every_paragraph (.byCA_218_5 ((true, true)))
  | .byCA_17631 => interpretationOf library specificIncomeFromCA_25102Code specificIncomeFromCA_25102Plan
      .specificIncomeFromCA_25102 .specificIncomeFromCA_25102 specificIncomeFromCA_25102_every_paragraph (.byCA_17631 (⟨(.qualified401 true), .creatorOfTrust, (.lend true true none none), 2025, true, ⟨none, none, true⟩, ⟨none, none, true⟩, false⟩))
  | .byCA_17632 => interpretationOf library specificIncomeFromCA_25102Code specificIncomeFromCA_25102Plan
      .specificIncomeFromCA_25102 .specificIncomeFromCA_25102 specificIncomeFromCA_25102_every_paragraph (.byCA_17632 (⟨(.qualified401 true), .creatorOfTrust, (.lend true true none none), 2025, true, ⟨none, none, true⟩, ⟨none, none, true⟩, false⟩))
  | .byCA_17636 => interpretationOf library specificIncomeFromCA_25102Code specificIncomeFromCA_25102Plan
      .specificIncomeFromCA_25102 .specificIncomeFromCA_25102 specificIncomeFromCA_25102_every_paragraph (.byCA_17636 ((.qualified401 true)))
  | .byCA_17638 => interpretationOf library specificIncomeFromCA_25102Code specificIncomeFromCA_25102Plan
      .specificIncomeFromCA_25102 .specificIncomeFromCA_25102 specificIncomeFromCA_25102_every_paragraph (.byCA_17638 (⟨(.qualified401 true), .creatorOfTrust, (.lend true true none none), 2025, true, ⟨none, none, true⟩, ⟨none, none, true⟩, false⟩))
  | .byCA_23701b => interpretationOf library specificIncomeFromCA_25102Code specificIncomeFromCA_25102Plan
      .specificIncomeFromCA_25102 .specificIncomeFromCA_25102 specificIncomeFromCA_25102_every_paragraph (.byCA_23701b ((.order true true)))
  | .byCA_23701c => interpretationOf library specificIncomeFromCA_25102Code specificIncomeFromCA_25102Plan
      .specificIncomeFromCA_25102 .specificIncomeFromCA_25102 specificIncomeFromCA_25102_every_paragraph (.byCA_23701c ((.cemetery true)))
  | .byCA_23701e => interpretationOf library specificIncomeFromCA_25102Code specificIncomeFromCA_25102Plan
      .specificIncomeFromCA_25102 .specificIncomeFromCA_25102 specificIncomeFromCA_25102_every_paragraph (.byCA_23701e ((.tradeBody false true)))
  | .byCA_23701g => interpretationOf library specificIncomeFromCA_25102Code specificIncomeFromCA_25102Plan
      .specificIncomeFromCA_25102 .specificIncomeFromCA_25102 specificIncomeFromCA_25102_every_paragraph (.byCA_23701g ((.social true)))
  | .byCA_23701i => interpretationOf library specificIncomeFromCA_25102Code specificIncomeFromCA_25102Plan
      .specificIncomeFromCA_25102 .specificIncomeFromCA_25102 specificIncomeFromCA_25102_every_paragraph (.byCA_23701i ((.veba true true)))
  | .byCA_23701j => interpretationOf library specificIncomeFromCA_25102Code specificIncomeFromCA_25102Plan
      .specificIncomeFromCA_25102 .specificIncomeFromCA_25102 specificIncomeFromCA_25102_every_paragraph (.byCA_23701j ((.localTeachers true true true)))
  | .byCA_23701k => interpretationOf library specificIncomeFromCA_25102Code specificIncomeFromCA_25102Plan
      .specificIncomeFromCA_25102 .specificIncomeFromCA_25102 specificIncomeFromCA_25102_every_paragraph (.byCA_23701k ((.commonTreasury true)))
  | .byCA_23701p => interpretationOf library specificIncomeFromCA_25102Code specificIncomeFromCA_25102Plan
      .specificIncomeFromCA_25102 .specificIncomeFromCA_25102 specificIncomeFromCA_25102_every_paragraph (.byCA_23701p ((.selfEmployedPlan true false)))
  | .byCA_23701w => interpretationOf library specificIncomeFromCA_25102Code specificIncomeFromCA_25102Plan
      .specificIncomeFromCA_25102 .specificIncomeFromCA_25102 specificIncomeFromCA_25102_every_paragraph (.byCA_23701w ((.post 75 23 100 true)))
  | .byCA_23701z => interpretationOf library specificIncomeFromCA_25102Code specificIncomeFromCA_25102Plan
      .specificIncomeFromCA_25102 .specificIncomeFromCA_25102 specificIncomeFromCA_25102_every_paragraph (.byCA_23701z ((.pool 125 true)))
  | .byCA_23736_2 => interpretationOf library specificIncomeFromCA_25102Code specificIncomeFromCA_25102Plan
      .specificIncomeFromCA_25102 .specificIncomeFromCA_25102 specificIncomeFromCA_25102_every_paragraph (.byCA_23736_2 (⟨true, .none, 20251231, ⟨(.qualified401 true), .unrelated, (.lend true true none none), 2025, true, ⟨none, none, true⟩, ⟨none, none, true⟩, false⟩⟩))

def catalog : List Code := [
  .byCA_60546, .byCA_8127, .byCA_8150, .byCA_9174, .byCA_11522,
  .byCA_38562, .byCA_1609_8, .byCA_1752_1, .byCA_1815, .byCA_2134,
  .byCA_13411, .byCA_13502, .byCA_13517, .byCA_13531, .byCA_13534,
  .byCA_13560, .byCA_13561, .byCA_13562, .byCA_13601, .byCA_13615,
  .byCA_13620, .byCA_13622, .byCA_13680, .byCA_13810, .byCA_13820_7,
  .byCA_13820_9, .byCA_13820, .byCA_13830_13, .byCA_13830_1, .byCA_13830_3,
  .byCA_13830_4, .byCA_13830_8, .byCA_14000, .byCA_14001, .byCA_14002,
  .byCA_16702, .byCA_16731, .byCA_16750, .byCA_16800, .byCA_16810,
  .byCA_16820, .byCA_16830, .byCA_16850, .byCA_16851, .byCA_16860,
  .byCA_16861, .byCA_16880, .byCA_16881, .byUS_2054, .byUS_2208,
  .byUS_2209, .byCA_30212, .byCA_38401, .byCA_40051, .byCA_40053,
  .byCA_60362, .byCA_7728, .byCA_8751, .byUS_4403, .byUS_4904,
  .byCA_60062, .byCA_60103, .byCA_60112, .byCA_60113, .byCA_60653,
  .byCA_8620, .byCA_8621, .byCA_9304, .byCA_24637, .byCA_24675,
  .byCA_24725, .byUS_482, .byCA_19004, .byUS_6165, .byUS_6657,
  .byCA_23301_5, .byCA_23301_6, .byCA_23305_2, .byCA_23305, .byCA_23305a,
  .byCA_23362, .byCA_23363, .byCA_18037, .byCA_24309, .byCA_24948,
  .byCA_24949_3, .byCA_24949, .byCA_24961, .byCA_24990_7, .byUS_109,
  .byCA_17278_5, .byCA_24351, .byCA_24354, .byCA_25102, .byCA_25103,
  .byCA_25104, .byCA_25116, .byCA_25126, .byCA_25129, .byCA_25130,
  .byCA_25131, .byCA_17510, .byCA_218_5, .byCA_17631, .byCA_17632,
  .byCA_17636, .byCA_17638, .byCA_23701b, .byCA_23701c, .byCA_23701e,
  .byCA_23701g, .byCA_23701i, .byCA_23701j, .byCA_23701k, .byCA_23701p,
  .byCA_23701w, .byCA_23701z, .byCA_23736_2]
end TaxLaw.SingleDecisionsSpecificCollectionLaw
