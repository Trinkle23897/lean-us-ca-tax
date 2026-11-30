import TaxLaw.SingleDecisionsSpecificOtherStateFromCA_6368_5Rules
namespace TaxLaw.SingleDecisionsSpecificOtherStateFromCA_6368_5Law
open Lean
open TaxLaw.SingleDecisionsLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def specificOtherStateFromCA_6368_5Code : SpecificOtherStateFromCA_6368_5Test → Code
  | .byCA_6368_5 .. => .byCA_6368_5
  | .byCA_6368_7 .. => .byCA_6368_7
  | .byCA_6369_1 .. => .byCA_6369_1
  | .byCA_6369_2 .. => .byCA_6369_2
  | .byCA_6369_5 .. => .byCA_6369_5
  | .byCA_6374 .. => .byCA_6374
  | .byCA_6375 .. => .byCA_6375
  | .byCA_6376_5 .. => .byCA_6376_5
  | .byCA_6379_5 .. => .byCA_6379_5
  | .byCA_6379 .. => .byCA_6379
  | .byCA_18003 .. => .byCA_18003
  | .byCA_18011 .. => .byCA_18011
  | .byCA_17131_3 .. => .byCA_17131_3
  | .byCA_24303 .. => .byCA_24303
  | .byCA_17151_1 .. => .byCA_17151_1
  | .byCA_17151_2 .. => .byCA_17151_2
  | .byCA_17156_1 .. => .byCA_17156_1
  | .byCA_17016 .. => .byCA_17016
  | .byCA_17142 .. => .byCA_17142
  | .byCA_17952 .. => .byCA_17952
  | .byCA_17953 .. => .byCA_17953
  | .byCA_17936 .. => .byCA_17936
  | .byCA_17946 .. => .byCA_17946
  | .byCA_17948_2 .. => .byCA_17948_2
  | .byCA_19907 .. => .byCA_19907

theorem specificOtherStateFromCA_6368_5_every_paragraph (x : SpecificOtherStateFromCA_6368_5Test) :
    coveredRows (specificOtherStateFromCA_6368_5Plan x) (specificOtherStateFromCA_6368_5Code x).words ∧
    consequence ⟨specificOtherStateFromCA_6368_5Code x,some true,.specificOtherStateFromCA_6368_5 x⟩ = .effect (.specificOtherStateFromCA_6368_5 (decidePlan (specificOtherStateFromCA_6368_5Plan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def specificOtherStateFromCA_17954Code : SpecificOtherStateFromCA_17954Test → Code
  | .byCA_17954 .. => .byCA_17954
  | .byCA_6271 .. => .byCA_6271
  | .byCA_6274 .. => .byCA_6274
  | .byCA_6284 .. => .byCA_6284
  | .byCA_17743 .. => .byCA_17743
  | .byCA_17744 .. => .byCA_17744
  | .byCA_17779 .. => .byCA_17779

theorem specificOtherStateFromCA_17954_every_paragraph (x : SpecificOtherStateFromCA_17954Test) :
    coveredRows (specificOtherStateFromCA_17954Plan x) (specificOtherStateFromCA_17954Code x).words ∧
    consequence ⟨specificOtherStateFromCA_17954Code x,some true,.specificOtherStateFromCA_17954 x⟩ = .effect (.specificOtherStateFromCA_17954 (decidePlan (specificOtherStateFromCA_17954Plan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def specificProcedureCode : SpecificProcedureTest → Code
  | .byCA_19120 .. => .byCA_19120
  | .byCA_19295_2 .. => .byCA_19295_2
  | .byCA_19295 .. => .byCA_19295
  | .byCA_19178 .. => .byCA_19178
  | .byCA_19542_3 .. => .byCA_19542_3
  | .byCA_19706 .. => .byCA_19706
  | .byUS_7201 .. => .byUS_7201
  | .byUS_7203 .. => .byUS_7203
  | .byUS_7483 .. => .byUS_7483
  | .byUS_7486 .. => .byUS_7486
  | .byUS_6407 .. => .byUS_6407

theorem specificProcedure_every_paragraph (x : SpecificProcedureTest) :
    coveredRows (specificProcedurePlan x) (specificProcedureCode x).words ∧
    consequence ⟨specificProcedureCode x,some true,.specificProcedure x⟩ = .effect (.specificProcedure (decidePlan (specificProcedurePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def specificProceedsCode : SpecificProceedsTest → Code
  | .byCA_4656_5 .. => .byCA_4656_5

theorem specificProceeds_every_paragraph (x : SpecificProceedsTest) :
    coveredRows (specificProceedsPlan x) (specificProceedsCode x).words ∧
    consequence ⟨specificProceedsCode x,some true,.specificProceeds x⟩ = .effect (.specificProceeds (decidePlan (specificProceedsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def specificPropertyCollectionCode : SpecificPropertyCollectionTest → Code
  | .byCA_2504 .. => .byCA_2504
  | .byCA_2611_4 .. => .byCA_2611_4
  | .byCA_2635_5 .. => .byCA_2635_5
  | .byCA_2635 .. => .byCA_2635
  | .byCA_2927 .. => .byCA_2927
  | .byCA_2955 .. => .byCA_2955

theorem specificPropertyCollection_every_paragraph (x : SpecificPropertyCollectionTest) :
    coveredRows (specificPropertyCollectionPlan x) (specificPropertyCollectionCode x).words ∧
    consequence ⟨specificPropertyCollectionCode x,some true,.specificPropertyCollection x⟩ = .effect (.specificPropertyCollection (decidePlan (specificPropertyCollectionPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def specificPropertyReliefCode : SpecificPropertyReliefTest → Code
  | .byCA_214_3 .. => .byCA_214_3

theorem specificPropertyRelief_every_paragraph (x : SpecificPropertyReliefTest) :
    coveredRows (specificPropertyReliefPlan x) (specificPropertyReliefCode x).words ∧
    consequence ⟨specificPropertyReliefCode x,some true,.specificPropertyRelief x⟩ = .effect (.specificPropertyRelief (decidePlan (specificPropertyReliefPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def specificRollCode : SpecificRollTest → Code
  | .byCA_747 .. => .byCA_747
  | .byCA_1367 .. => .byCA_1367
  | .byCA_414 .. => .byCA_414
  | .byCA_4841 .. => .byCA_4841
  | .byCA_4988 .. => .byCA_4988
  | .byCA_5073 .. => .byCA_5073
  | .byCA_5086_1 .. => .byCA_5086_1

theorem specificRoll_every_paragraph (x : SpecificRollTest) :
    coveredRows (specificRollPlan x) (specificRollCode x).words ∧
    consequence ⟨specificRollCode x,some true,.specificRoll x⟩ = .effect (.specificRoll (decidePlan (specificRollPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def specificStampedCode : SpecificStampedTest → Code
  | .byUS_5275 .. => .byUS_5275
  | .byUS_5111 .. => .byUS_5111
  | .byCA_30176_2 .. => .byCA_30176_2
  | .byCA_30178_2 .. => .byCA_30178_2
  | .byCA_30003 .. => .byCA_30003
  | .byCA_30101 .. => .byCA_30101
  | .byCA_31003 .. => .byCA_31003

theorem specificStamped_every_paragraph (x : SpecificStampedTest) :
    coveredRows (specificStampedPlan x) (specificStampedCode x).words ∧
    consequence ⟨specificStampedCode x,some true,.specificStamped x⟩ = .effect (.specificStamped (decidePlan (specificStampedPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def specificSurchargesCode : SpecificSurchargesTest → Code
  | .byCA_44005 .. => .byCA_44005
  | .byCA_55363 .. => .byCA_55363
  | .byCA_50108_1 .. => .byCA_50108_1

theorem specificSurcharges_every_paragraph (x : SpecificSurchargesTest) :
    coveredRows (specificSurchargesPlan x) (specificSurchargesCode x).words ∧
    consequence ⟨specificSurchargesCode x,some true,.specificSurcharges x⟩ = .effect (.specificSurcharges (decidePlan (specificSurchargesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def specificTaxSaleCode : SpecificTaxSaleTest → Code
  | .byCA_3802 .. => .byCA_3802
  | .byCA_3950 .. => .byCA_3950
  | .byCA_3962 .. => .byCA_3962
  | .byCA_3964 .. => .byCA_3964
  | .byCA_3966 .. => .byCA_3966
  | .byCA_3967 .. => .byCA_3967
  | .byCA_3969 .. => .byCA_3969
  | .byCA_4116 .. => .byCA_4116

theorem specificTaxSale_every_paragraph (x : SpecificTaxSaleTest) :
    coveredRows (specificTaxSalePlan x) (specificTaxSaleCode x).words ∧
    consequence ⟨specificTaxSaleCode x,some true,.specificTaxSale x⟩ = .effect (.specificTaxSale (decidePlan (specificTaxSalePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def specificTradeCode : SpecificTradeTest → Code
  | .byCA_6451 .. => .byCA_6451
  | .byCA_6454 .. => .byCA_6454
  | .byCA_6457 .. => .byCA_6457
  | .byCA_6594 .. => .byCA_6594
  | .byCA_6811 .. => .byCA_6811
  | .byCA_6813 .. => .byCA_6813
  | .byCA_6826 .. => .byCA_6826
  | .byCA_6831 .. => .byCA_6831
  | .byCA_6832_6 .. => .byCA_6832_6
  | .byCA_6067 .. => .byCA_6067
  | .byCA_6070 .. => .byCA_6070
  | .byCA_6152 .. => .byCA_6152
  | .byCA_6154 .. => .byCA_6154
  | .byCA_6156 .. => .byCA_6156
  | .byCA_6162 .. => .byCA_6162
  | .byCA_6172 .. => .byCA_6172
  | .byCA_6051_6 .. => .byCA_6051_6
  | .byCA_6201_6 .. => .byCA_6201_6
  | .byCA_6206 .. => .byCA_6206
  | .byCA_6249 .. => .byCA_6249
  | .byCA_6007_5 .. => .byCA_6007_5
  | .byCA_6008 .. => .byCA_6008
  | .byCA_6009_1 .. => .byCA_6009_1
  | .byCA_6041_1 .. => .byCA_6041_1
  | .byCA_6042 .. => .byCA_6042

theorem specificTrade_every_paragraph (x : SpecificTradeTest) :
    coveredRows (specificTradePlan x) (specificTradeCode x).words ∧
    consequence ⟨specificTradeCode x,some true,.specificTrade x⟩ = .effect (.specificTrade (decidePlan (specificTradePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .byCA_6368_5 => interpretationOf library specificOtherStateFromCA_6368_5Code specificOtherStateFromCA_6368_5Plan
      .specificOtherStateFromCA_6368_5 .specificOtherStateFromCA_6368_5 specificOtherStateFromCA_6368_5_every_paragraph (.byCA_6368_5 ((.railFreight true)))
  | .byCA_6368_7 => interpretationOf library specificOtherStateFromCA_6368_5Code specificOtherStateFromCA_6368_5Plan
      .specificOtherStateFromCA_6368_5 .specificOtherStateFromCA_6368_5 specificOtherStateFromCA_6368_5_every_paragraph (.byCA_6368_7 ((.passenger true true)))
  | .byCA_6369_1 => interpretationOf library specificOtherStateFromCA_6368_5Code specificOtherStateFromCA_6368_5Plan
      .specificOtherStateFromCA_6368_5 .specificOtherStateFromCA_6368_5 specificOtherStateFromCA_6368_5_every_paragraph (.byCA_6369_1 ((.hemodialysis (.implant true true) false)))
  | .byCA_6369_2 => interpretationOf library specificOtherStateFromCA_6368_5Code specificOtherStateFromCA_6368_5Plan
      .specificOtherStateFromCA_6368_5 .specificOtherStateFromCA_6368_5 specificOtherStateFromCA_6368_5_every_paragraph (.byCA_6369_2 ((.mobility true true)))
  | .byCA_6369_5 => interpretationOf library specificOtherStateFromCA_6368_5Code specificOtherStateFromCA_6368_5Plan
      .specificOtherStateFromCA_6368_5 .specificOtherStateFromCA_6368_5 specificOtherStateFromCA_6368_5_every_paragraph (.byCA_6369_5 ((.oxygen true true)))
  | .byCA_6374 => interpretationOf library specificOtherStateFromCA_6368_5Code specificOtherStateFromCA_6368_5Plan
      .specificOtherStateFromCA_6368_5 .specificOtherStateFromCA_6368_5 specificOtherStateFromCA_6368_5_every_paragraph (.byCA_6374 ((.elderly true true 125 125)))
  | .byCA_6375 => interpretationOf library specificOtherStateFromCA_6368_5Code specificOtherStateFromCA_6368_5Plan
      .specificOtherStateFromCA_6368_5 .specificOtherStateFromCA_6368_5 specificOtherStateFromCA_6368_5_every_paragraph (.byCA_6375 ((.poverty true true true)))
  | .byCA_6376_5 => interpretationOf library specificOtherStateFromCA_6368_5Code specificOtherStateFromCA_6368_5Plan
      .specificOtherStateFromCA_6368_5 .specificOtherStateFromCA_6368_5 specificOtherStateFromCA_6368_5_every_paragraph (.byCA_6376_5 ((.commonKitchen true true 64)))
  | .byCA_6379_5 => interpretationOf library specificOtherStateFromCA_6368_5Code specificOtherStateFromCA_6368_5Plan
      .specificOtherStateFromCA_6368_5 .specificOtherStateFromCA_6368_5 specificOtherStateFromCA_6368_5_every_paragraph (.byCA_6379_5 ((.circular true true true)))
  | .byCA_6379 => interpretationOf library specificOtherStateFromCA_6368_5Code specificOtherStateFromCA_6368_5Plan
      .specificOtherStateFromCA_6368_5 .specificOtherStateFromCA_6368_5 specificOtherStateFromCA_6368_5_every_paragraph (.byCA_6379 ((.usedHome false true)))
  | .byCA_18003 => interpretationOf library specificOtherStateFromCA_6368_5Code specificOtherStateFromCA_6368_5Plan
      .specificOtherStateFromCA_6368_5 .specificOtherStateFromCA_6368_5 specificOtherStateFromCA_6368_5_every_paragraph (.byCA_18003 (⟨true, true, true, false, 82000, 125, ⟨125, 125, 125, 125⟩⟩))
  | .byCA_18011 => interpretationOf library specificOtherStateFromCA_6368_5Code specificOtherStateFromCA_6368_5Plan
      .specificOtherStateFromCA_6368_5 .specificOtherStateFromCA_6368_5 specificOtherStateFromCA_6368_5_every_paragraph (.byCA_18011 (⟨"sample", true, true, true, true, true, true, true, true, true⟩))
  | .byCA_17131_3 => interpretationOf library specificOtherStateFromCA_6368_5Code specificOtherStateFromCA_6368_5Plan
      .specificOtherStateFromCA_6368_5 .specificOtherStateFromCA_6368_5 specificOtherStateFromCA_6368_5_every_paragraph (.byCA_17131_3 (⟨true, 125, 125⟩))
  | .byCA_24303 => interpretationOf library specificOtherStateFromCA_6368_5Code specificOtherStateFromCA_6368_5Plan
      .specificOtherStateFromCA_6368_5 .specificOtherStateFromCA_6368_5 specificOtherStateFromCA_6368_5_every_paragraph (.byCA_24303 (⟨true, 125, 125⟩))
  | .byCA_17151_1 => interpretationOf library specificOtherStateFromCA_6368_5Code specificOtherStateFromCA_6368_5Plan
      .specificOtherStateFromCA_6368_5 .specificOtherStateFromCA_6368_5 specificOtherStateFromCA_6368_5_every_paragraph (.byCA_17151_1 (⟨2026, ⟨2026, 7, 6⟩, true, true, 1000, 1800, 0, 1⟩))
  | .byCA_17151_2 => interpretationOf library specificOtherStateFromCA_6368_5Code specificOtherStateFromCA_6368_5Plan
      .specificOtherStateFromCA_6368_5 .specificOtherStateFromCA_6368_5 specificOtherStateFromCA_6368_5_every_paragraph (.byCA_17151_2 (⟨2026, ⟨2026, 7, 6⟩, true, true, (.designatedArea 5000), 5000, 50000000, 10000⟩))
  | .byCA_17156_1 => interpretationOf library specificOtherStateFromCA_6368_5Code specificOtherStateFromCA_6368_5Plan
      .specificOtherStateFromCA_6368_5 .specificOtherStateFromCA_6368_5 specificOtherStateFromCA_6368_5_every_paragraph (.byCA_17156_1 (⟨.victim, true, true, true, true, false, true, 125⟩))
  | .byCA_17016 => interpretationOf library specificOtherStateFromCA_6368_5Code specificOtherStateFromCA_6368_5Plan
      .specificOtherStateFromCA_6368_5 .specificOtherStateFromCA_6368_5 specificOtherStateFromCA_6368_5_every_paragraph (.byCA_17016 (⟨true, false⟩))
  | .byCA_17142 => interpretationOf library specificOtherStateFromCA_6368_5Code specificOtherStateFromCA_6368_5Plan
      .specificOtherStateFromCA_6368_5 .specificOtherStateFromCA_6368_5 specificOtherStateFromCA_6368_5_every_paragraph (.byCA_17142 (.credit46))
  | .byCA_17952 => interpretationOf library specificOtherStateFromCA_6368_5Code specificOtherStateFromCA_6368_5Plan
      .specificOtherStateFromCA_6368_5 .specificOtherStateFromCA_6368_5 specificOtherStateFromCA_6368_5_every_paragraph (.byCA_17952 (⟨true, true, true, true⟩))
  | .byCA_17953 => interpretationOf library specificOtherStateFromCA_6368_5Code specificOtherStateFromCA_6368_5Plan
      .specificOtherStateFromCA_6368_5 .specificOtherStateFromCA_6368_5 specificOtherStateFromCA_6368_5_every_paragraph (.byCA_17953 (⟨true, true, 125, none⟩))
  | .byCA_17936 => interpretationOf library specificOtherStateFromCA_6368_5Code specificOtherStateFromCA_6368_5Plan
      .specificOtherStateFromCA_6368_5 .specificOtherStateFromCA_6368_5 specificOtherStateFromCA_6368_5_every_paragraph (.byCA_17936 (⟨.lp, true, true, true, true, ⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, none, true, 82000, 125, 82000, none, none, none, 125⟩))
  | .byCA_17946 => interpretationOf library specificOtherStateFromCA_6368_5Code specificOtherStateFromCA_6368_5Plan
      .specificOtherStateFromCA_6368_5 .specificOtherStateFromCA_6368_5 specificOtherStateFromCA_6368_5_every_paragraph (.byCA_17946 (⟨.llc, true, false, true, true, ⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, (.some ⟨⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, true⟩), true, 82000, 125, 82000, (.some ⟨true, true, 125, 125, true⟩), (.some ⟨500, 500, true, true, 82000⟩), (.some 125), 125⟩))
  | .byCA_17948_2 => interpretationOf library specificOtherStateFromCA_6368_5Code specificOtherStateFromCA_6368_5Plan
      .specificOtherStateFromCA_6368_5 .specificOtherStateFromCA_6368_5 specificOtherStateFromCA_6368_5_every_paragraph (.byCA_17948_2 (⟨.llp, true, true, false, true, ⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, none, true, 82000, 125, 82000, none, none, none, 125⟩))
  | .byCA_19907 => interpretationOf library specificOtherStateFromCA_6368_5Code specificOtherStateFromCA_6368_5Plan
      .specificOtherStateFromCA_6368_5 .specificOtherStateFromCA_6368_5 specificOtherStateFromCA_6368_5_every_paragraph (.byCA_19907 (⟨⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, none, none, .codified, .ordinary, .unsettled⟩))
  | .byCA_17954 => interpretationOf library specificOtherStateFromCA_17954Code specificOtherStateFromCA_17954Plan
      .specificOtherStateFromCA_17954 .specificOtherStateFromCA_17954 specificOtherStateFromCA_17954_every_paragraph (.byCA_17954 (⟨true, true, none⟩))
  | .byCA_6271 => interpretationOf library specificOtherStateFromCA_17954Code specificOtherStateFromCA_17954Plan
      .specificOtherStateFromCA_17954 .specificOtherStateFromCA_17954 specificOtherStateFromCA_17954_every_paragraph (.byCA_6271 (⟨true, false⟩))
  | .byCA_6274 => interpretationOf library specificOtherStateFromCA_17954Code specificOtherStateFromCA_17954Plan
      .specificOtherStateFromCA_17954 .specificOtherStateFromCA_17954 specificOtherStateFromCA_17954_every_paragraph (.byCA_6274 (⟨true, false⟩))
  | .byCA_6284 => interpretationOf library specificOtherStateFromCA_17954Code specificOtherStateFromCA_17954Plan
      .specificOtherStateFromCA_17954 .specificOtherStateFromCA_17954 specificOtherStateFromCA_17954_every_paragraph (.byCA_6284 (⟨.aircraft, false, true, false, false, false, false, false, false, false, true⟩))
  | .byCA_17743 => interpretationOf library specificOtherStateFromCA_17954Code specificOtherStateFromCA_17954Plan
      .specificOtherStateFromCA_17954 .specificOtherStateFromCA_17954 specificOtherStateFromCA_17954_every_paragraph (.byCA_17743 (⟨false, true, 125, 125, ⟨125, 125⟩, ⟨125, 125⟩, true⟩))
  | .byCA_17744 => interpretationOf library specificOtherStateFromCA_17954Code specificOtherStateFromCA_17954Plan
      .specificOtherStateFromCA_17954 .specificOtherStateFromCA_17954 specificOtherStateFromCA_17954_every_paragraph (.byCA_17744 (⟨false, true, 125, 125, ⟨125, 125⟩, ⟨125, 125⟩, true⟩))
  | .byCA_17779 => interpretationOf library specificOtherStateFromCA_17954Code specificOtherStateFromCA_17954Plan
      .specificOtherStateFromCA_17954 .specificOtherStateFromCA_17954 specificOtherStateFromCA_17954_every_paragraph (.byCA_17779 (⟨.contingentUntaxed, 82000, true, false, true, true, 2025⟩))
  | .byCA_19120 => interpretationOf library specificProcedureCode specificProcedurePlan
      .specificProcedure .specificProcedure specificProcedure_every_paragraph (.byCA_19120 (⟨125, ⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, true, false, ⟨2025, 5, 15⟩⟩))
  | .byCA_19295_2 => interpretationOf library specificProcedureCode specificProcedurePlan
      .specificProcedure .specificProcedure specificProcedure_every_paragraph (.byCA_19295_2 (⟨2025, 5, 15⟩))
  | .byCA_19295 => interpretationOf library specificProcedureCode specificProcedurePlan
      .specificProcedure .specificProcedure specificProcedure_every_paragraph (.byCA_19295 (⟨2025, 5, 15⟩))
  | .byCA_19178 => interpretationOf library specificProcedureCode specificProcedurePlan
      .specificProcedure .specificProcedure specificProcedure_every_paragraph (.byCA_19178 (⟨true, true, true, true, false, true⟩))
  | .byCA_19542_3 => interpretationOf library specificProcedureCode specificProcedurePlan
      .specificProcedure .specificProcedure specificProcedure_every_paragraph (.byCA_19542_3 (true))
  | .byCA_19706 => interpretationOf library specificProcedureCode specificProcedurePlan
      .specificProcedure .specificProcedure specificProcedure_every_paragraph (.byCA_19706 (⟨.returnOrInformation, true, true, true, true, true, true, 125, true, true, true⟩))
  | .byUS_7201 => interpretationOf library specificProcedureCode specificProcedurePlan
      .specificProcedure .specificProcedure specificProcedure_every_paragraph (.byUS_7201 (⟨.returnOrInformation, true, true, true, true, true, true, 125, true, true, true⟩))
  | .byUS_7203 => interpretationOf library specificProcedureCode specificProcedurePlan
      .specificProcedure .specificProcedure specificProcedure_every_paragraph (.byUS_7203 (⟨.returnOrInformation, true, true, true, true, true, true, 125, true, true, true⟩))
  | .byUS_7483 => interpretationOf library specificProcedureCode specificProcedurePlan
      .specificProcedure .specificProcedure specificProcedure_every_paragraph (.byUS_7483 (⟨⟨2025, 5, 15⟩, false, false, none, false, 125, none, false, 125, 125, false⟩))
  | .byUS_7486 => interpretationOf library specificProcedureCode specificProcedurePlan
      .specificProcedure .specificProcedure specificProcedure_every_paragraph (.byUS_7486 (⟨⟨2025, 5, 15⟩, true, true, none, true, 125, none, true, 125, 125, true⟩))
  | .byUS_6407 => interpretationOf library specificProcedureCode specificProcedurePlan
      .specificProcedure .specificProcedure specificProcedure_every_paragraph (.byUS_6407 (⟨2025, 5, 15⟩))
  | .byCA_4656_5 => interpretationOf library specificProceedsCode specificProceedsPlan
      .specificProceeds .specificProceeds specificProceeds_every_paragraph (.byCA_4656_5 (⟨2025, 5, 15⟩))
  | .byCA_2504 => interpretationOf library specificPropertyCollectionCode specificPropertyCollectionPlan
      .specificPropertyCollection .specificPropertyCollection specificPropertyCollection_every_paragraph (.byCA_2504 (.currency))
  | .byCA_2611_4 => interpretationOf library specificPropertyCollectionCode specificPropertyCollectionPlan
      .specificPropertyCollection .specificPropertyCollection specificPropertyCollection_every_paragraph (.byCA_2611_4 (⟨125, 125, true, true, true, true, true, true, 125⟩))
  | .byCA_2635_5 => interpretationOf library specificPropertyCollectionCode specificPropertyCollectionPlan
      .specificPropertyCollection .specificPropertyCollection specificPropertyCollection_every_paragraph (.byCA_2635_5 (⟨125, 125, true, true, true, true, true, true, 125⟩))
  | .byCA_2635 => interpretationOf library specificPropertyCollectionCode specificPropertyCollectionPlan
      .specificPropertyCollection .specificPropertyCollection specificPropertyCollection_every_paragraph (.byCA_2635 (⟨125, 125, true, true, true, true, true, true, 125⟩))
  | .byCA_2927 => interpretationOf library specificPropertyCollectionCode specificPropertyCollectionPlan
      .specificPropertyCollection .specificPropertyCollection specificPropertyCollection_every_paragraph (.byCA_2927 ((.cons (125, 125) [])))
  | .byCA_2955 => interpretationOf library specificPropertyCollectionCode specificPropertyCollectionPlan
      .specificPropertyCollection .specificPropertyCollection specificPropertyCollection_every_paragraph (.byCA_2955 (⟨true, true, true, 125, 125, none, true, true, 125, true, 3⟩))
  | .byCA_214_3 => interpretationOf library specificPropertyReliefCode specificPropertyReliefPlan
      .specificPropertyRelief .specificPropertyRelief specificPropertyRelief_every_paragraph (.byCA_214_3 (⟨false, false, true, true, 125, 125, true, true, true, true, true, false, true, 2025, true, true, true, true⟩))
  | .byCA_747 => interpretationOf library specificRollCode specificRollPlan
      .specificRoll .specificRoll specificRoll_every_paragraph (.byCA_747 (⟨.allocation, ⟨2025, 5, 15⟩, (.cons ⟨2025, 5, 15⟩ []), none, true, ⟨2025, 5, 15⟩, true, true, 125, none, true⟩))
  | .byCA_1367 => interpretationOf library specificRollCode specificRollPlan
      .specificRoll .specificRoll specificRoll_every_paragraph (.byCA_1367 ((.cons 125 [])))
  | .byCA_414 => interpretationOf library specificRollCode specificRollPlan
      .specificRoll .specificRoll specificRoll_every_paragraph (.byCA_414 (true))
  | .byCA_4841 => interpretationOf library specificRollCode specificRollPlan
      .specificRoll .specificRoll specificRoll_every_paragraph (.byCA_4841 (true))
  | .byCA_4988 => interpretationOf library specificRollCode specificRollPlan
      .specificRoll .specificRoll specificRoll_every_paragraph (.byCA_4988 ((.cons 125 [])))
  | .byCA_5073 => interpretationOf library specificRollCode specificRollPlan
      .specificRoll .specificRoll specificRoll_every_paragraph (.byCA_5073 (true))
  | .byCA_5086_1 => interpretationOf library specificRollCode specificRollPlan
      .specificRoll .specificRoll specificRoll_every_paragraph (.byCA_5086_1 (⟨2025, 5, 15⟩))
  | .byUS_5275 => interpretationOf library specificStampedCode specificStampedPlan
      .specificStamped .specificStamped specificStamped_every_paragraph (.byUS_5275 (⟨.approvedDenatured, ⟨2025, 5, 15⟩, true, true, true, false, true, true, true, true, true, true, false⟩))
  | .byUS_5111 => interpretationOf library specificStampedCode specificStampedPlan
      .specificStamped .specificStamped specificStamped_every_paragraph (.byUS_5111 (⟨125, 125, .food, true, ⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, true, 125, true, 125, true, true⟩))
  | .byCA_30176_2 => interpretationOf library specificStampedCode specificStampedPlan
      .specificStamped .specificStamped specificStamped_every_paragraph (.byCA_30176_2 (⟨⟨2025, 5, 15⟩, (.returned 125 125 125), 125, 125, true, true, true⟩))
  | .byCA_30178_2 => interpretationOf library specificStampedCode specificStampedPlan
      .specificStamped .specificStamped specificStamped_every_paragraph (.byCA_30178_2 (⟨⟨2025, 5, 15⟩, (.shipped ⟨2025, 5, 15⟩ true true), 125, 125, true, true, true⟩))
  | .byCA_30003 => interpretationOf library specificStampedCode specificStampedPlan
      .specificStamped .specificStamped specificStamped_every_paragraph (.byCA_30003 (⟨.noTobacco, true, 125, 125, 125⟩))
  | .byCA_30101 => interpretationOf library specificStampedCode specificStampedPlan
      .specificStamped .specificStamped specificStamped_every_paragraph (.byCA_30101 (⟨(.roll ⟨.noTobacco, true, 125, 125, 125⟩ 3), 125, ⟨2025, 5, 15⟩, true, true, 125⟩))
  | .byCA_31003 => interpretationOf library specificStampedCode specificStampedPlan
      .specificStamped .specificStamped specificStamped_every_paragraph (.byCA_31003 (⟨⟨true, true, false⟩, ⟨2025, 5, 15⟩, true, true, true, none, 125, true, (.verifiedCity "sample" "sample"), 125⟩))
  | .byCA_44005 => interpretationOf library specificSurchargesCode specificSurchargesPlan
      .specificSurcharges .specificSurcharges specificSurcharges_every_paragraph (.byCA_44005 (⟨⟨2025, 5, 15⟩, true, 30, true, false, true, true, ⟨2025, 5, 15⟩, none, true, false, true, 125, true⟩))
  | .byCA_55363 => interpretationOf library specificSurchargesCode specificSurchargesPlan
      .specificSurcharges .specificSurcharges specificSurcharges_every_paragraph (.byCA_55363 (true))
  | .byCA_50108_1 => interpretationOf library specificSurchargesCode specificSurchargesPlan
      .specificSurcharges .specificSurcharges specificSurcharges_every_paragraph (.byCA_50108_1 (⟨⟨2025, 5, 15⟩, true, true, true, 125, 125, true⟩))
  | .byCA_3802 => interpretationOf library specificTaxSaleCode specificTaxSalePlan
      .specificTaxSale .specificTaxSale specificTaxSale_every_paragraph (.byCA_3802 (⟨2025, 5, 15⟩))
  | .byCA_3950 => interpretationOf library specificTaxSaleCode specificTaxSalePlan
      .specificTaxSale .specificTaxSale specificTaxSale_every_paragraph (.byCA_3950 (⟨true, true, true, true, true, true, true, false, true, true⟩))
  | .byCA_3962 => interpretationOf library specificTaxSaleCode specificTaxSalePlan
      .specificTaxSale .specificTaxSale specificTaxSale_every_paragraph (.byCA_3962 (⟨true, true, true, true, true, true, true, false, true, true⟩))
  | .byCA_3964 => interpretationOf library specificTaxSaleCode specificTaxSalePlan
      .specificTaxSale .specificTaxSale specificTaxSale_every_paragraph (.byCA_3964 (⟨true, true, true, true, true, true, true, false, true, true⟩))
  | .byCA_3966 => interpretationOf library specificTaxSaleCode specificTaxSalePlan
      .specificTaxSale .specificTaxSale specificTaxSale_every_paragraph (.byCA_3966 (⟨true, true, true, true, true, true, true, false, true, true⟩))
  | .byCA_3967 => interpretationOf library specificTaxSaleCode specificTaxSalePlan
      .specificTaxSale .specificTaxSale specificTaxSale_every_paragraph (.byCA_3967 (⟨true, true, true, true, true, true, true, false, true, true⟩))
  | .byCA_3969 => interpretationOf library specificTaxSaleCode specificTaxSalePlan
      .specificTaxSale .specificTaxSale specificTaxSale_every_paragraph (.byCA_3969 (⟨true, true, true, true, true, true, true, false, true, true⟩))
  | .byCA_4116 => interpretationOf library specificTaxSaleCode specificTaxSalePlan
      .specificTaxSale .specificTaxSale specificTaxSale_every_paragraph (.byCA_4116 (⟨true, 125, ⟨2025, 5, 15⟩, none, ⟨2025, 5, 15⟩, true, true, true, true⟩))
  | .byCA_6451 => interpretationOf library specificTradeCode specificTradePlan
      .specificTrade .specificTrade specificTrade_every_paragraph (.byCA_6451 (⟨2025, 5, 15⟩))
  | .byCA_6454 => interpretationOf library specificTradeCode specificTradePlan
      .specificTrade .specificTrade specificTrade_every_paragraph (.byCA_6454 ((true, (false, false))))
  | .byCA_6457 => interpretationOf library specificTradeCode specificTradePlan
      .specificTrade .specificTrade specificTrade_every_paragraph (.byCA_6457 ((.leasedOut 125)))
  | .byCA_6594 => interpretationOf library specificTradeCode specificTradePlan
      .specificTrade .specificTrade specificTrade_every_paragraph (.byCA_6594 ((true, (125, 125))))
  | .byCA_6811 => interpretationOf library specificTradeCode specificTradePlan
      .specificTrade .specificTrade specificTrade_every_paragraph (.byCA_6811 (⟨true, 125, 125, ⟨2025, 5, 15⟩, none, none, none, none, none, ⟨2025, 5, 15⟩, false⟩))
  | .byCA_6813 => interpretationOf library specificTradeCode specificTradePlan
      .specificTrade .specificTrade specificTrade_every_paragraph (.byCA_6813 ((true, true)))
  | .byCA_6826 => interpretationOf library specificTradeCode specificTradePlan
      .specificTrade .specificTrade specificTrade_every_paragraph (.byCA_6826 ((.cons 125 [])))
  | .byCA_6831 => interpretationOf library specificTradeCode specificTradePlan
      .specificTrade .specificTrade specificTrade_every_paragraph (.byCA_6831 ((true, true)))
  | .byCA_6832_6 => interpretationOf library specificTradeCode specificTradePlan
      .specificTrade .specificTrade specificTrade_every_paragraph (.byCA_6832_6 ((true, true)))
  | .byCA_6067 => interpretationOf library specificTradeCode specificTradePlan
      .specificTrade .specificTrade specificTrade_every_paragraph (.byCA_6067 (⟨125, true, true, true, true, true, true⟩))
  | .byCA_6070 => interpretationOf library specificTradeCode specificTradePlan
      .specificTrade .specificTrade specificTrade_every_paragraph (.byCA_6070 (⟨true, ⟨2000, 4, 28⟩, ⟨2019, 3, 12⟩⟩))
  | .byCA_6152 => interpretationOf library specificTradeCode specificTradePlan
      .specificTrade .specificTrade specificTrade_every_paragraph (.byCA_6152 (.stateDSS))
  | .byCA_6154 => interpretationOf library specificTradeCode specificTradePlan
      .specificTrade .specificTrade specificTrade_every_paragraph (.byCA_6154 (⟨⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, none⟩))
  | .byCA_6156 => interpretationOf library specificTradeCode specificTradePlan
      .specificTrade .specificTrade specificTrade_every_paragraph (.byCA_6156 (.stateDSS))
  | .byCA_6162 => interpretationOf library specificTradeCode specificTradePlan
      .specificTrade .specificTrade specificTrade_every_paragraph (.byCA_6162 (.stateDSS))
  | .byCA_6172 => interpretationOf library specificTradeCode specificTradePlan
      .specificTrade .specificTrade specificTrade_every_paragraph (.byCA_6172 (⟨⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, (.some ⟨2025, 5, 15⟩)⟩))
  | .byCA_6051_6 => interpretationOf library specificTradeCode specificTradePlan
      .specificTrade .specificTrade specificTrade_every_paragraph (.byCA_6051_6 (⟨false, true, true⟩))
  | .byCA_6201_6 => interpretationOf library specificTradeCode specificTradePlan
      .specificTrade .specificTrade specificTrade_every_paragraph (.byCA_6201_6 (⟨false, true, true⟩))
  | .byCA_6206 => interpretationOf library specificTradeCode specificTradePlan
      .specificTrade .specificTrade specificTrade_every_paragraph (.byCA_6206 (.sale))
  | .byCA_6249 => interpretationOf library specificTradeCode specificTradePlan
      .specificTrade .specificTrade specificTrade_every_paragraph (.byCA_6249 (⟨.vehicle, ⟨.individual, true, 500, true, true⟩, ⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, true, true, true, true, true, true, true, true, none, true, true, none⟩))
  | .byCA_6007_5 => interpretationOf library specificTradeCode specificTradePlan
      .specificTrade .specificTrade specificTrade_every_paragraph (.byCA_6007_5 (⟨⟨2025, 5, 15⟩, true, true, true, true, true, true, none, none⟩))
  | .byCA_6008 => interpretationOf library specificTradeCode specificTradePlan
      .specificTrade .specificTrade specificTrade_every_paragraph (.byCA_6008 (⟨⟨2025, 5, 15⟩, true, true, true, true, true, true, none, none⟩))
  | .byCA_6009_1 => interpretationOf library specificTradeCode specificTradePlan
      .specificTrade .specificTrade specificTrade_every_paragraph (.byCA_6009_1 (⟨⟨2025, 5, 15⟩, true, true, true, true, true, true, none, none⟩))
  | .byCA_6041_1 => interpretationOf library specificTradeCode specificTradePlan
      .specificTrade .specificTrade specificTrade_every_paragraph (.byCA_6041_1 (⟨true, true, (.cons .communication []), (.cons .payment []), true, none, true, ⟨⟨⟨125, 125, 125⟩, ⟨125, 125, 125⟩⟩, ⟨⟨125, 125, 125⟩, ⟨125, 125, 125⟩⟩, true, .none, true, true, true, true⟩, true, true, true⟩))
  | .byCA_6042 => interpretationOf library specificTradeCode specificTradePlan
      .specificTrade .specificTrade specificTrade_every_paragraph (.byCA_6042 (⟨true, true, (.cons .virtualCurrency []), (.cons .listing []), false, none, true, ⟨⟨⟨125, 125, 125⟩, ⟨125, 125, 125⟩⟩, ⟨⟨125, 125, 125⟩, ⟨125, 125, 125⟩⟩, true, (.onlyTradeShows 5 2025 true), true, true, true, true⟩, true, true, true⟩))

def catalog : List Code := [
  .byCA_6368_5, .byCA_6368_7, .byCA_6369_1, .byCA_6369_2, .byCA_6369_5,
  .byCA_6374, .byCA_6375, .byCA_6376_5, .byCA_6379_5, .byCA_6379,
  .byCA_18003, .byCA_18011, .byCA_17131_3, .byCA_24303, .byCA_17151_1,
  .byCA_17151_2, .byCA_17156_1, .byCA_17016, .byCA_17142, .byCA_17952,
  .byCA_17953, .byCA_17936, .byCA_17946, .byCA_17948_2, .byCA_19907,
  .byCA_17954, .byCA_6271, .byCA_6274, .byCA_6284, .byCA_17743,
  .byCA_17744, .byCA_17779, .byCA_19120, .byCA_19295_2, .byCA_19295,
  .byCA_19178, .byCA_19542_3, .byCA_19706, .byUS_7201, .byUS_7203,
  .byUS_7483, .byUS_7486, .byUS_6407, .byCA_4656_5, .byCA_2504,
  .byCA_2611_4, .byCA_2635_5, .byCA_2635, .byCA_2927, .byCA_2955,
  .byCA_214_3, .byCA_747, .byCA_1367, .byCA_414, .byCA_4841,
  .byCA_4988, .byCA_5073, .byCA_5086_1, .byUS_5275, .byUS_5111,
  .byCA_30176_2, .byCA_30178_2, .byCA_30003, .byCA_30101, .byCA_31003,
  .byCA_44005, .byCA_55363, .byCA_50108_1, .byCA_3802, .byCA_3950,
  .byCA_3962, .byCA_3964, .byCA_3966, .byCA_3967, .byCA_3969,
  .byCA_4116, .byCA_6451, .byCA_6454, .byCA_6457, .byCA_6594,
  .byCA_6811, .byCA_6813, .byCA_6826, .byCA_6831, .byCA_6832_6,
  .byCA_6067, .byCA_6070, .byCA_6152, .byCA_6154, .byCA_6156,
  .byCA_6162, .byCA_6172, .byCA_6051_6, .byCA_6201_6, .byCA_6206,
  .byCA_6249, .byCA_6007_5, .byCA_6008, .byCA_6009_1, .byCA_6041_1,
  .byCA_6042]
end TaxLaw.SingleDecisionsSpecificOtherStateFromCA_6368_5Law
