import TaxLaw.SingleDecisionsSpecificLevyRules
namespace TaxLaw.SingleDecisionsSpecificLevyLaw
open Lean
open TaxLaw.SingleDecisionsLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def specificLevyCode : SpecificLevyTest → Code
  | .byUS_5854 .. => .byUS_5854
  | .byCA_7238 .. => .byCA_7238
  | .byCA_7282 .. => .byCA_7282
  | .byCA_7284_2 .. => .byCA_7284_2
  | .byCA_7284_4 .. => .byCA_7284_4
  | .byCA_7287_9 .. => .byCA_7287_9
  | .byCA_7288_5 .. => .byCA_7288_5
  | .byCA_2203 .. => .byCA_2203
  | .byCA_2208_5 .. => .byCA_2208_5
  | .byCA_2208 .. => .byCA_2208
  | .byCA_7202_8 .. => .byCA_7202_8
  | .byCA_75_13 .. => .byCA_75_13
  | .byCA_75_14 .. => .byCA_75_14
  | .byCA_75_20 .. => .byCA_75_20
  | .byCA_75_22 .. => .byCA_75_22
  | .byCA_75_32 .. => .byCA_75_32
  | .byCA_75_71 .. => .byCA_75_71
  | .byCA_75_7 .. => .byCA_75_7

theorem specificLevy_every_paragraph (x : SpecificLevyTest) :
    coveredRows (specificLevyPlan x) (specificLevyCode x).words ∧
    consequence ⟨specificLevyCode x,some true,.specificLevy x⟩ = .effect (.specificLevy (decidePlan (specificLevyPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def specificOtherIncomeCode : SpecificOtherIncomeTest → Code
  | .byUS_442 .. => .byUS_442
  | .byUS_64 .. => .byUS_64
  | .byUS_65 .. => .byUS_65
  | .byUS_1501 .. => .byUS_1501
  | .byUS_612 .. => .byUS_612
  | .byUS_581 .. => .byUS_581
  | .byUS_722 .. => .byUS_722
  | .byUS_723 .. => .byUS_723
  | .byUS_741 .. => .byUS_741
  | .byUS_742 .. => .byUS_742
  | .byUS_753 .. => .byUS_753
  | .byUS_2002 .. => .byUS_2002
  | .byUS_2203 .. => .byUS_2203
  | .byUS_878 .. => .byUS_878
  | .byUS_78 .. => .byUS_78
  | .byUS_82 .. => .byUS_82
  | .byUS_671 .. => .byUS_671
  | .byUS_1461 .. => .byUS_1461
  | .byUS_1462 .. => .byUS_1462

theorem specificOtherIncome_every_paragraph (x : SpecificOtherIncomeTest) :
    coveredRows (specificOtherIncomePlan x) (specificOtherIncomeCode x).words ∧
    consequence ⟨specificOtherIncomeCode x,some true,.specificOtherIncome x⟩ = .effect (.specificOtherIncome (decidePlan (specificOtherIncomePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def specificOtherStateCode : SpecificOtherStateTest → Code
  | .byCA_24632 .. => .byCA_24632
  | .byCA_24633 .. => .byCA_24633
  | .byCA_17131_13 .. => .byCA_17131_13
  | .byCA_17131_14 .. => .byCA_17131_14
  | .byCA_17131_18 .. => .byCA_17131_18
  | .byCA_17131_9 .. => .byCA_17131_9
  | .byCA_17132_1 .. => .byCA_17132_1
  | .byCA_17132_7 .. => .byCA_17132_7
  | .byCA_17141_1 .. => .byCA_17141_1
  | .byCA_17153_5 .. => .byCA_17153_5
  | .byCA_17155_5 .. => .byCA_17155_5
  | .byCA_17156_5 .. => .byCA_17156_5
  | .byCA_17157 .. => .byCA_17157
  | .byCA_24315 .. => .byCA_24315
  | .byCA_17134 .. => .byCA_17134
  | .byCA_17005 .. => .byCA_17005
  | .byCA_17007 .. => .byCA_17007
  | .byCA_17009 .. => .byCA_17009
  | .byCA_17011 .. => .byCA_17011
  | .byCA_17017 .. => .byCA_17017
  | .byCA_17018 .. => .byCA_17018
  | .byCA_17019 .. => .byCA_17019
  | .byCA_17020_5 .. => .byCA_17020_5
  | .byCA_17026 .. => .byCA_17026
  | .byCA_17030 .. => .byCA_17030

theorem specificOtherState_every_paragraph (x : SpecificOtherStateTest) :
    coveredRows (specificOtherStatePlan x) (specificOtherStateCode x).words ∧
    consequence ⟨specificOtherStateCode x,some true,.specificOtherState x⟩ = .effect (.specificOtherState (decidePlan (specificOtherStatePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def specificOtherStateFromCA_17031Code : SpecificOtherStateFromCA_17031Test → Code
  | .byCA_17031 .. => .byCA_17031
  | .byCA_17033 .. => .byCA_17033
  | .byCA_23032 .. => .byCA_23032
  | .byCA_23034 .. => .byCA_23034
  | .byCA_23049_1 .. => .byCA_23049_1
  | .byCA_23049_2 .. => .byCA_23049_2
  | .byCA_23054 .. => .byCA_23054
  | .byCA_23055 .. => .byCA_23055
  | .byCA_23057 .. => .byCA_23057
  | .byCA_17133 .. => .byCA_17133
  | .byCA_17273 .. => .byCA_17273
  | .byCA_17299_8 .. => .byCA_17299_8
  | .byCA_24447 .. => .byCA_24447
  | .byCA_17851_5 .. => .byCA_17851_5
  | .byCA_17853 .. => .byCA_17853
  | .byCA_17854 .. => .byCA_17854
  | .byCA_17131_6 .. => .byCA_17131_6
  | .byCA_17146 .. => .byCA_17146
  | .byCA_17154 .. => .byCA_17154
  | .byCA_24870 .. => .byCA_24870
  | .byCA_24874 .. => .byCA_24874
  | .byCA_6006_3 .. => .byCA_6006_3
  | .byCA_6023 .. => .byCA_6023
  | .byCA_6024 .. => .byCA_6024
  | .byCA_6094_1 .. => .byCA_6094_1

theorem specificOtherStateFromCA_17031_every_paragraph (x : SpecificOtherStateFromCA_17031Test) :
    coveredRows (specificOtherStateFromCA_17031Plan x) (specificOtherStateFromCA_17031Code x).words ∧
    consequence ⟨specificOtherStateFromCA_17031Code x,some true,.specificOtherStateFromCA_17031 x⟩ = .effect (.specificOtherStateFromCA_17031 (decidePlan (specificOtherStateFromCA_17031Plan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def specificOtherStateFromCA_24301Code : SpecificOtherStateFromCA_24301Test → Code
  | .byCA_24301 .. => .byCA_24301
  | .byCA_17087_6 .. => .byCA_17087_6
  | .byCA_24272_2 .. => .byCA_24272_2
  | .byCA_24276 .. => .byCA_24276
  | .byCA_18155 .. => .byCA_18155
  | .byCA_24323 .. => .byCA_24323
  | .byCA_24442_5 .. => .byCA_24442_5
  | .byCA_24302 .. => .byCA_24302
  | .byCA_6352 .. => .byCA_6352
  | .byCA_6354 .. => .byCA_6354
  | .byCA_6356 .. => .byCA_6356
  | .byCA_6357 .. => .byCA_6357
  | .byCA_6358_2 .. => .byCA_6358_2
  | .byCA_6358_4 .. => .byCA_6358_4
  | .byCA_6359_1 .. => .byCA_6359_1
  | .byCA_6359_3 .. => .byCA_6359_3
  | .byCA_6359_7 .. => .byCA_6359_7
  | .byCA_6360_1 .. => .byCA_6360_1
  | .byCA_6360 .. => .byCA_6360
  | .byCA_6361_5 .. => .byCA_6361_5
  | .byCA_6362_3 .. => .byCA_6362_3
  | .byCA_6363_2 .. => .byCA_6363_2
  | .byCA_6363_7 .. => .byCA_6363_7
  | .byCA_6363_8 .. => .byCA_6363_8
  | .byCA_6366_5 .. => .byCA_6366_5

theorem specificOtherStateFromCA_24301_every_paragraph (x : SpecificOtherStateFromCA_24301Test) :
    coveredRows (specificOtherStateFromCA_24301Plan x) (specificOtherStateFromCA_24301Code x).words ∧
    consequence ⟨specificOtherStateFromCA_24301Code x,some true,.specificOtherStateFromCA_24301 x⟩ = .effect (.specificOtherStateFromCA_24301 (decidePlan (specificOtherStateFromCA_24301Plan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .byUS_5854 => interpretationOf library specificLevyCode specificLevyPlan
      .specificLevy .specificLevy specificLevy_every_paragraph (.byUS_5854 (⟨⟨2025, 5, 15⟩, false, true, true, true, true, 3⟩))
  | .byCA_7238 => interpretationOf library specificLevyCode specificLevyPlan
      .specificLevy .specificLevy specificLevy_every_paragraph (.byCA_7238 ((true, 125)))
  | .byCA_7282 => interpretationOf library specificLevyCode specificLevyPlan
      .specificLevy .specificLevy specificLevy_every_paragraph (.byCA_7282 (.stateParkSite))
  | .byCA_7284_2 => interpretationOf library specificLevyCode specificLevyPlan
      .specificLevy .specificLevy specificLevy_every_paragraph (.byCA_7284_2 ((true, .electricity)))
  | .byCA_7284_4 => interpretationOf library specificLevyCode specificLevyPlan
      .specificLevy .specificLevy specificLevy_every_paragraph (.byCA_7284_4 ((true, true)))
  | .byCA_7287_9 => interpretationOf library specificLevyCode specificLevyPlan
      .specificLevy .specificLevy specificLevy_every_paragraph (.byCA_7287_9 ((true, false)))
  | .byCA_7288_5 => interpretationOf library specificLevyCode specificLevyPlan
      .specificLevy .specificLevy specificLevy_every_paragraph (.byCA_7288_5 ((125, 125)))
  | .byCA_2203 => interpretationOf library specificLevyCode specificLevyPlan
      .specificLevy .specificLevy specificLevy_every_paragraph (.byCA_2203 (.city))
  | .byCA_2208_5 => interpretationOf library specificLevyCode specificLevyPlan
      .specificLevy .specificLevy specificLevy_every_paragraph (.byCA_2208_5 (.city))
  | .byCA_2208 => interpretationOf library specificLevyCode specificLevyPlan
      .specificLevy .specificLevy specificLevy_every_paragraph (.byCA_2208 (.city))
  | .byCA_7202_8 => interpretationOf library specificLevyCode specificLevyPlan
      .specificLevy .specificLevy specificLevy_every_paragraph (.byCA_7202_8 ((true, true)))
  | .byCA_75_13 => interpretationOf library specificLevyCode specificLevyPlan
      .specificLevy .specificLevy specificLevy_every_paragraph (.byCA_75_13 (⟨true, .manufactured5800, true, true⟩))
  | .byCA_75_14 => interpretationOf library specificLevyCode specificLevyPlan
      .specificLevy .specificLevy specificLevy_every_paragraph (.byCA_75_14 (⟨true, .manufactured5800, true, true⟩))
  | .byCA_75_20 => interpretationOf library specificLevyCode specificLevyPlan
      .specificLevy .specificLevy specificLevy_every_paragraph (.byCA_75_20 (⟨⟨.household, true, none, true, true, false, false, none, 92, 125⟩, 125, 125, 125⟩))
  | .byCA_75_22 => interpretationOf library specificLevyCode specificLevyPlan
      .specificLevy .specificLevy specificLevy_every_paragraph (.byCA_75_22 (⟨.household, false, none, false, false, false, false, none, 92, 125⟩))
  | .byCA_75_32 => interpretationOf library specificLevyCode specificLevyPlan
      .specificLevy .specificLevy specificLevy_every_paragraph (.byCA_75_32 ((false, false)))
  | .byCA_75_71 => interpretationOf library specificLevyCode specificLevyPlan
      .specificLevy .specificLevy specificLevy_every_paragraph (.byCA_75_71 ((true, false)))
  | .byCA_75_7 => interpretationOf library specificLevyCode specificLevyPlan
      .specificLevy .specificLevy specificLevy_every_paragraph (.byCA_75_7 (⟨true, .manufactured5800, true, true⟩))
  | .byUS_442 => interpretationOf library specificOtherIncomeCode specificOtherIncomePlan
      .specificOtherIncome .specificOtherIncome specificOtherIncome_every_paragraph (.byUS_442 (⟨true, true, none, true, true, true, true, 125, true⟩))
  | .byUS_64 => interpretationOf library specificOtherIncomeCode specificOtherIncomePlan
      .specificOtherIncome .specificOtherIncome specificOtherIncome_every_paragraph (.byUS_64 (⟨true, true, true, true, 125⟩))
  | .byUS_65 => interpretationOf library specificOtherIncomeCode specificOtherIncomePlan
      .specificOtherIncome .specificOtherIncome specificOtherIncome_every_paragraph (.byUS_65 (⟨true, false, false, false, (.negSucc 1999)⟩))
  | .byUS_1501 => interpretationOf library specificOtherIncomeCode specificOtherIncomePlan
      .specificOtherIncome .specificOtherIncome specificOtherIncome_every_paragraph (.byUS_1501 (⟨⟨⟨125, 125⟩, ⟨125, 125⟩⟩, (.cons ⟨⟨125, 125⟩, ⟨125, 125⟩⟩ []), true, none, false, true, true⟩))
  | .byUS_612 => interpretationOf library specificOtherIncomeCode specificOtherIncomePlan
      .specificOtherIncome .specificOtherIncome specificOtherIncome_every_paragraph (.byUS_612 (⟨.critical1, none, 125, 125, 125, 125, 125, 82000, true, true⟩))
  | .byUS_581 => interpretationOf library specificOtherIncomeCode specificOtherIncomePlan
      .specificOtherIncome .specificOtherIncome specificOtherIncome_every_paragraph (.byUS_581 (⟨true, true, true, true, true⟩))
  | .byUS_722 => interpretationOf library specificOtherIncomeCode specificOtherIncomePlan
      .specificOtherIncome .specificOtherIncome specificOtherIncome_every_paragraph (.byUS_722 (⟨125, 125, 125, true, ⟨125, 125, 125, 125⟩, true⟩))
  | .byUS_723 => interpretationOf library specificOtherIncomeCode specificOtherIncomePlan
      .specificOtherIncome .specificOtherIncome specificOtherIncome_every_paragraph (.byUS_723 (⟨125, 125, 125, true, ⟨125, 125, 125, 125⟩, true⟩))
  | .byUS_741 => interpretationOf library specificOtherIncomeCode specificOtherIncomePlan
      .specificOtherIncome .specificOtherIncome specificOtherIncome_every_paragraph (.byUS_741 (⟨125, 125, 125, 125, ⟨125, 125, 125, 125⟩⟩))
  | .byUS_742 => interpretationOf library specificOtherIncomeCode specificOtherIncomePlan
      .specificOtherIncome .specificOtherIncome specificOtherIncome_every_paragraph (.byUS_742 ((.cost 125)))
  | .byUS_753 => interpretationOf library specificOtherIncomeCode specificOtherIncomePlan
      .specificOtherIncome .specificOtherIncome specificOtherIncome_every_paragraph (.byUS_753 (⟨true, 125, 125, 125, true, 125, true, true, true⟩))
  | .byUS_2002 => interpretationOf library specificOtherIncomeCode specificOtherIncomePlan
      .specificOtherIncome .specificOtherIncome specificOtherIncome_every_paragraph (.byUS_2002 (⟨true, true, true⟩))
  | .byUS_2203 => interpretationOf library specificOtherIncomeCode specificOtherIncomePlan
      .specificOtherIncome .specificOtherIncome specificOtherIncome_every_paragraph (.byUS_2203 (⟨true, true, true⟩))
  | .byUS_878 => interpretationOf library specificOtherIncomeCode specificOtherIncomePlan
      .specificOtherIncome .specificOtherIncome specificOtherIncome_every_paragraph (.byUS_878 (true))
  | .byUS_78 => interpretationOf library specificOtherIncomeCode specificOtherIncomePlan
      .specificOtherIncome .specificOtherIncome specificOtherIncome_every_paragraph (.byUS_78 (⟨2018, true, false, 1, 1940, 2018⟩))
  | .byUS_82 => interpretationOf library specificOtherIncomeCode specificOtherIncomePlan
      .specificOtherIncome .specificOtherIncome specificOtherIncome_every_paragraph (.byUS_82 (⟨true, 125, 125⟩))
  | .byUS_671 => interpretationOf library specificOtherIncomeCode specificOtherIncomePlan
      .specificOtherIncome .specificOtherIncome specificOtherIncome_every_paragraph (.byUS_671 (⟨⟨260, 260, true⟩, ⟨true, .qualifyingWill, true, true, 260, 260, true, true, true⟩, ⟨true, true, true, true, true, true, true⟩, true, true, true, true, true, 260, true, true, true, true, 260, true⟩))
  | .byUS_1461 => interpretationOf library specificOtherIncomeCode specificOtherIncomePlan
      .specificOtherIncome .specificOtherIncome specificOtherIncome_every_paragraph (.byUS_1461 (⟨125, 125, 125, 125, 125, true, 125⟩))
  | .byUS_1462 => interpretationOf library specificOtherIncomeCode specificOtherIncomePlan
      .specificOtherIncome .specificOtherIncome specificOtherIncome_every_paragraph (.byUS_1462 (⟨125, 125, 125, 125, 125, true, 125⟩))
  | .byCA_24632 => interpretationOf library specificOtherStateCode specificOtherStatePlan
      .specificOtherState .specificOtherState specificOtherState_every_paragraph (.byCA_24632 (⟨true, ⟨true, true, none, true, true, true, true, 125, true⟩, true, true, false, true, true, 92, 5⟩))
  | .byCA_24633 => interpretationOf library specificOtherStateCode specificOtherStatePlan
      .specificOtherState .specificOtherState specificOtherState_every_paragraph (.byCA_24633 (⟨true, true, none, true, true, true, true, 125, true⟩))
  | .byCA_17131_13 => interpretationOf library specificOtherStateCode specificOtherStatePlan
      .specificOtherState .specificOtherState specificOtherState_every_paragraph (.byCA_17131_13 (⟨.wic8257, true, ⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, 125, true, (.cons ⟨125, 125⟩ []), 125⟩))
  | .byCA_17131_14 => interpretationOf library specificOtherStateCode specificOtherStatePlan
      .specificOtherState .specificOtherState specificOtherState_every_paragraph (.byCA_17131_14 (⟨.victimGov13955And13970, true, ⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, 125, true, (.cons ⟨125, 125⟩ []), 125⟩))
  | .byCA_17131_18 => interpretationOf library specificOtherStateCode specificOtherStatePlan
      .specificOtherState .specificOtherState specificOtherState_every_paragraph (.byCA_17131_18 (⟨.gov15990, true, ⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, 125, true, (.cons ⟨125, 125⟩ []), 125⟩))
  | .byCA_17131_9 => interpretationOf library specificOtherStateCode specificOtherStatePlan
      .specificOtherState .specificOtherState specificOtherState_every_paragraph (.byCA_17131_9 (⟨.wic123066, true, ⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, 125, true, (.cons ⟨125, 125⟩ []), 125⟩))
  | .byCA_17132_1 => interpretationOf library specificOtherStateCode specificOtherStatePlan
      .specificOtherState .specificOtherState specificOtherState_every_paragraph (.byCA_17132_1 (⟨.nonresidentAlienAgent18537c, true, ⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, 365, true, [], 365⟩))
  | .byCA_17132_7 => interpretationOf library specificOtherStateCode specificOtherStatePlan
      .specificOtherState .specificOtherState specificOtherState_every_paragraph (.byCA_17132_7 (⟨.ray103c10, true, ⟨2024, 5, 15⟩, ⟨2024, 5, 15⟩, 2025, true, (.cons ⟨2025, 2025⟩ []), 2025⟩))
  | .byCA_17141_1 => interpretationOf library specificOtherStateCode specificOtherStatePlan
      .specificOtherState .specificOtherState specificOtherState_every_paragraph (.byCA_17141_1 (⟨.premiumSubsidyGov100800, true, ⟨2026, 5, 15⟩, ⟨2026, 5, 15⟩, 10000, true, [], 10000⟩))
  | .byCA_17153_5 => interpretationOf library specificOtherStateCode specificOtherStatePlan
      .specificOtherState .specificOtherState specificOtherState_every_paragraph (.byCA_17153_5 (⟨.consumerRecyclingValue14502, true, ⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, 160, true, (.cons ⟨170, 175⟩ []), 180⟩))
  | .byCA_17155_5 => interpretationOf library specificOtherStateCode specificOtherStatePlan
      .specificOtherState .specificOtherState specificOtherState_every_paragraph (.byCA_17155_5 (⟨.humanitarianForcedLaborWWII, true, ⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, 9930, true, [], 9910⟩))
  | .byCA_17156_5 => interpretationOf library specificOtherStateCode specificOtherStatePlan
      .specificOtherState .specificOtherState specificOtherState_every_paragraph (.byCA_17156_5 (⟨.canadaInternmentRedress, true, ⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, 125, true, (.cons ⟨125, 125⟩ []), 125⟩))
  | .byCA_17157 => interpretationOf library specificOtherStateCode specificOtherStatePlan
      .specificOtherState .specificOtherState specificOtherState_every_paragraph (.byCA_17157 (⟨.claimantPenal4904, true, ⟨2025, 1, 1⟩, ⟨2025, 11, 1⟩, 5000, false, (.cons ⟨40000, 29000⟩ []), 0⟩))
  | .byCA_24315 => interpretationOf library specificOtherStateCode specificOtherStatePlan
      .specificOtherState .specificOtherState specificOtherState_every_paragraph (.byCA_24315 (⟨.consumerRecyclingValue14502, true, ⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, 160, true, (.cons ⟨170, 175⟩ []), 180⟩))
  | .byCA_17134 => interpretationOf library specificOtherStateCode specificOtherStatePlan
      .specificOtherState .specificOtherState specificOtherState_every_paragraph (.byCA_17134 (⟨.expressPostsecondaryGovernmentOrEligibleSchool, true, true, true, true, true, .incomeBased1098e, true, true, true⟩))
  | .byCA_17005 => interpretationOf library specificOtherStateCode specificOtherStatePlan
      .specificOtherState .specificOtherState specificOtherState_every_paragraph (.byCA_17005 (.natural))
  | .byCA_17007 => interpretationOf library specificOtherStateCode specificOtherStatePlan
      .specificOtherState .specificOtherState specificOtherState_every_paragraph (.byCA_17007 (.natural))
  | .byCA_17009 => interpretationOf library specificOtherStateCode specificOtherStatePlan
      .specificOtherState .specificOtherState specificOtherState_every_paragraph (.byCA_17009 (.jointStock))
  | .byCA_17011 => interpretationOf library specificOtherStateCode specificOtherStatePlan
      .specificOtherState .specificOtherState specificOtherState_every_paragraph (.byCA_17011 (⟨5, ⟨2025, 5, 15⟩⟩))
  | .byCA_17017 => interpretationOf library specificOtherStateCode specificOtherStatePlan
      .specificOtherState .specificOtherState specificOtherState_every_paragraph (.byCA_17017 (.state))
  | .byCA_17018 => interpretationOf library specificOtherStateCode specificOtherStatePlan
      .specificOtherState .specificOtherState specificOtherState_every_paragraph (.byCA_17018 (.state))
  | .byCA_17019 => interpretationOf library specificOtherStateCode specificOtherStatePlan
      .specificOtherState .specificOtherState specificOtherState_every_paragraph (.byCA_17019 (.state))
  | .byCA_17020_5 => interpretationOf library specificOtherStateCode specificOtherStatePlan
      .specificOtherState .specificOtherState specificOtherState_every_paragraph (.byCA_17020_5 ((true, (125, 125))))
  | .byCA_17026 => interpretationOf library specificOtherStateCode specificOtherStatePlan
      .specificOtherState .specificOtherState specificOtherState_every_paragraph (.byCA_17026 (⟨2025, 5, 15⟩))
  | .byCA_17030 => interpretationOf library specificOtherStateCode specificOtherStatePlan
      .specificOtherState .specificOtherState specificOtherState_every_paragraph (.byCA_17030 (⟨false, true, true, true, "sample"⟩))
  | .byCA_17031 => interpretationOf library specificOtherStateFromCA_17031Code specificOtherStateFromCA_17031Plan
      .specificOtherStateFromCA_17031 .specificOtherStateFromCA_17031 specificOtherStateFromCA_17031_every_paragraph (.byCA_17031 (⟨true, true, true, true, "sample"⟩))
  | .byCA_17033 => interpretationOf library specificOtherStateFromCA_17031Code specificOtherStateFromCA_17031Plan
      .specificOtherStateFromCA_17031 .specificOtherStateFromCA_17031 specificOtherStateFromCA_17031_every_paragraph (.byCA_17033 (⟨true, true, false, true, true⟩))
  | .byCA_23032 => interpretationOf library specificOtherStateFromCA_17031Code specificOtherStateFromCA_17031Plan
      .specificOtherStateFromCA_17031 .specificOtherStateFromCA_17031 specificOtherStateFromCA_17031_every_paragraph (.byCA_23032 (⟨5, ⟨2025, 5, 15⟩⟩))
  | .byCA_23034 => interpretationOf library specificOtherStateFromCA_17031Code specificOtherStateFromCA_17031Plan
      .specificOtherStateFromCA_17031 .specificOtherStateFromCA_17031 specificOtherStateFromCA_17031_every_paragraph (.byCA_23034 (.state))
  | .byCA_23049_1 => interpretationOf library specificOtherStateFromCA_17031Code specificOtherStateFromCA_17031Plan
      .specificOtherStateFromCA_17031 .specificOtherStateFromCA_17031 specificOtherStateFromCA_17031_every_paragraph (.byCA_23049_1 (⟨true, true, true, true, 125⟩))
  | .byCA_23049_2 => interpretationOf library specificOtherStateFromCA_17031Code specificOtherStateFromCA_17031Plan
      .specificOtherStateFromCA_17031 .specificOtherStateFromCA_17031 specificOtherStateFromCA_17031_every_paragraph (.byCA_23049_2 (⟨true, false, false, false, (.negSucc 1999)⟩))
  | .byCA_23054 => interpretationOf library specificOtherStateFromCA_17031Code specificOtherStateFromCA_17031Plan
      .specificOtherStateFromCA_17031 .specificOtherStateFromCA_17031 specificOtherStateFromCA_17031_every_paragraph (.byCA_23054 (⟨false, true, true, true, "sample"⟩))
  | .byCA_23055 => interpretationOf library specificOtherStateFromCA_17031Code specificOtherStateFromCA_17031Plan
      .specificOtherStateFromCA_17031 .specificOtherStateFromCA_17031 specificOtherStateFromCA_17031_every_paragraph (.byCA_23055 (⟨true, true, true, true, "sample"⟩))
  | .byCA_23057 => interpretationOf library specificOtherStateFromCA_17031Code specificOtherStateFromCA_17031Plan
      .specificOtherStateFromCA_17031 .specificOtherStateFromCA_17031 specificOtherStateFromCA_17031_every_paragraph (.byCA_23057 (⟨true, true, false, true, true⟩))
  | .byCA_17133 => interpretationOf library specificOtherStateFromCA_17031Code specificOtherStateFromCA_17031Plan
      .specificOtherStateFromCA_17031 .specificOtherStateFromCA_17031 specificOtherStateFromCA_17031_every_paragraph (.byCA_17133 (⟨(.government .california), true, true, true, true, 0, .formerTextConfirmed, none⟩))
  | .byCA_17273 => interpretationOf library specificOtherStateFromCA_17031Code specificOtherStateFromCA_17031Plan
      .specificOtherStateFromCA_17031 .specificOtherStateFromCA_17031 specificOtherStateFromCA_17031_every_paragraph (.byCA_17273 (⟨84000, (.cons (250, false) (.cons (250, false) (.cons (250, false) (.cons (250, false) (.cons (250, false) (.cons (250, false) (.cons (250, false) (.cons (250, false) (.cons (250, false) (.cons (250, false) (.cons (250, false) (.cons (250, false) []))))))))))))⟩))
  | .byCA_17299_8 => interpretationOf library specificOtherStateFromCA_17031Code specificOtherStateFromCA_17031Plan
      .specificOtherStateFromCA_17031 .specificOtherStateFromCA_17031 specificOtherStateFromCA_17031_every_paragraph (.byCA_17299_8 (⟨true, none, 2, 3, 4⟩))
  | .byCA_24447 => interpretationOf library specificOtherStateFromCA_17031Code specificOtherStateFromCA_17031Plan
      .specificOtherStateFromCA_17031 .specificOtherStateFromCA_17031 specificOtherStateFromCA_17031_every_paragraph (.byCA_24447 (⟨true, none, 2, 3, 4⟩))
  | .byCA_17851_5 => interpretationOf library specificOtherStateFromCA_17031Code specificOtherStateFromCA_17031Plan
      .specificOtherStateFromCA_17031 .specificOtherStateFromCA_17031 specificOtherStateFromCA_17031_every_paragraph (.byCA_17851_5 (⟨.lp, true, true, true, true, ⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, none, true, 82000, 125, 82000, none, none, none, 125⟩))
  | .byCA_17853 => interpretationOf library specificOtherStateFromCA_17031Code specificOtherStateFromCA_17031Plan
      .specificOtherStateFromCA_17031 .specificOtherStateFromCA_17031 specificOtherStateFromCA_17031_every_paragraph (.byCA_17853 (.personal))
  | .byCA_17854 => interpretationOf library specificOtherStateFromCA_17031Code specificOtherStateFromCA_17031Plan
      .specificOtherStateFromCA_17031 .specificOtherStateFromCA_17031 specificOtherStateFromCA_17031_every_paragraph (.byCA_17854 (⟨125, ⟨500, none, false⟩, 125, false, 500, 125, 125, 125, false⟩))
  | .byCA_17131_6 => interpretationOf library specificOtherStateFromCA_17031Code specificOtherStateFromCA_17031Plan
      .specificOtherStateFromCA_17031 .specificOtherStateFromCA_17031 specificOtherStateFromCA_17031_every_paragraph (.byCA_17131_6 (⟨true, 125, 125, 125, 125⟩))
  | .byCA_17146 => interpretationOf library specificOtherStateFromCA_17031Code specificOtherStateFromCA_17031Plan
      .specificOtherStateFromCA_17031 .specificOtherStateFromCA_17031 specificOtherStateFromCA_17031_every_paragraph (.byCA_17146 (⟨true, true, false, false, false, true, false, false, 70000⟩))
  | .byCA_17154 => interpretationOf library specificOtherStateFromCA_17031Code specificOtherStateFromCA_17031Plan
      .specificOtherStateFromCA_17031 .specificOtherStateFromCA_17031 specificOtherStateFromCA_17031_every_paragraph (.byCA_17154 (⟨⟨true, true, 125, 125, true, true⟩, ⟨true, true, 125, 125, true, true⟩, 125, 125, 125, 125, 125⟩))
  | .byCA_24870 => interpretationOf library specificOtherStateFromCA_17031Code specificOtherStateFromCA_17031Plan
      .specificOtherStateFromCA_17031 .specificOtherStateFromCA_17031 specificOtherStateFromCA_17031_every_paragraph (.byCA_24870 (⟨true, ⟨900000, 100000, true⟩, (.cons ⟨⟨5000000, (.cons ⟨2500000, 400⟩ (.cons ⟨2500000, 500⟩ [])), 0, 2500000, 0, 0⟩, ⟨true, true, (.some 30), true, 0, true, 0⟩⟩ (.cons ⟨⟨5000000, (.cons ⟨2500001, 400⟩ (.cons ⟨2499999, 500⟩ [])), 0, 2500001, 0, 0⟩, ⟨true, true, (.some 30), true, 2500001, true, 200000⟩⟩ (.cons ⟨⟨5000000, (.cons ⟨2500000, 400⟩ (.cons ⟨2500000, 500⟩ [])), 0, 2500000, 0, 0⟩, ⟨true, true, (.some 30), true, 0, true, 0⟩⟩ (.cons ⟨⟨5000000, (.cons ⟨2500000, 400⟩ (.cons ⟨2500000, 500⟩ [])), 0, 2500000, 0, 0⟩, ⟨true, true, (.some 30), true, 0, true, 0⟩⟩ [])))), true⟩))
  | .byCA_24874 => interpretationOf library specificOtherStateFromCA_17031Code specificOtherStateFromCA_17031Plan
      .specificOtherStateFromCA_17031 .specificOtherStateFromCA_17031 specificOtherStateFromCA_17031_every_paragraph (.byCA_24874 (⟨true, true, 1, true, true, true, true, true, true, true, true⟩))
  | .byCA_6006_3 => interpretationOf library specificOtherStateFromCA_17031Code specificOtherStateFromCA_17031Plan
      .specificOtherStateFromCA_17031 .specificOtherStateFromCA_17031 specificOtherStateFromCA_17031_every_paragraph (.byCA_6006_3 (⟨(.cons 125 []), 125, false, false, false, false⟩))
  | .byCA_6023 => interpretationOf library specificOtherStateFromCA_17031Code specificOtherStateFromCA_17031Plan
      .specificOtherStateFromCA_17031 .specificOtherStateFromCA_17031 specificOtherStateFromCA_17031_every_paragraph (.byCA_6023 (.train))
  | .byCA_6024 => interpretationOf library specificOtherStateFromCA_17031Code specificOtherStateFromCA_17031Plan
      .specificOtherStateFromCA_17031 .specificOtherStateFromCA_17031 specificOtherStateFromCA_17031_every_paragraph (.byCA_6024 (⟨true, 31, true, 31, true, true⟩))
  | .byCA_6094_1 => interpretationOf library specificOtherStateFromCA_17031Code specificOtherStateFromCA_17031Plan
      .specificOtherStateFromCA_17031 .specificOtherStateFromCA_17031 specificOtherStateFromCA_17031_every_paragraph (.byCA_6094_1 (⟨true, true, true, false, 125⟩))
  | .byCA_24301 => interpretationOf library specificOtherStateFromCA_24301Code specificOtherStateFromCA_24301Plan
      .specificOtherStateFromCA_24301 .specificOtherStateFromCA_24301 specificOtherStateFromCA_24301_every_paragraph (.byCA_24301 (⟨true, 125, 125⟩))
  | .byCA_17087_6 => interpretationOf library specificOtherStateFromCA_24301Code specificOtherStateFromCA_24301Plan
      .specificOtherStateFromCA_24301 .specificOtherStateFromCA_24301 specificOtherStateFromCA_24301_every_paragraph (.byCA_17087_6 (⟨true, true, true, 125⟩))
  | .byCA_24272_2 => interpretationOf library specificOtherStateFromCA_24301Code specificOtherStateFromCA_24301Plan
      .specificOtherStateFromCA_24301 .specificOtherStateFromCA_24301 specificOtherStateFromCA_24301_every_paragraph (.byCA_24272_2 (⟨true, false, false, false, false, false, 0, none, 0, 0, 0⟩))
  | .byCA_24276 => interpretationOf library specificOtherStateFromCA_24301Code specificOtherStateFromCA_24301Plan
      .specificOtherStateFromCA_24301 .specificOtherStateFromCA_24301 specificOtherStateFromCA_24301_every_paragraph (.byCA_24276 (⟨true, 2025, 2025, 125, 125⟩))
  | .byCA_18155 => interpretationOf library specificOtherStateFromCA_24301Code specificOtherStateFromCA_24301Plan
      .specificOtherStateFromCA_24301 .specificOtherStateFromCA_24301 specificOtherStateFromCA_24301_every_paragraph (.byCA_18155 (⟨.single, ⟨(.negSucc 3999), (.negSucc 5999)⟩, 20000, 0, false, true, (.negSucc 9999), ⟨⟨5000, 6000, 8000⟩, ⟨1000, 2000, 5000⟩, ⟨1000, 2000, 5000⟩⟩⟩))
  | .byCA_24323 => interpretationOf library specificOtherStateFromCA_24301Code specificOtherStateFromCA_24301Plan
      .specificOtherStateFromCA_24301 .specificOtherStateFromCA_24301 specificOtherStateFromCA_24301_every_paragraph (.byCA_24323 (⟨true, true, 125, 125⟩))
  | .byCA_24442_5 => interpretationOf library specificOtherStateFromCA_24301Code specificOtherStateFromCA_24301Plan
      .specificOtherStateFromCA_24301 .specificOtherStateFromCA_24301 specificOtherStateFromCA_24301_every_paragraph (.byCA_24442_5 (⟨true, 125, 125, 2025, 5, 2025, 5, 5, 125, 125, 125⟩))
  | .byCA_24302 => interpretationOf library specificOtherStateFromCA_24301Code specificOtherStateFromCA_24301Plan
      .specificOtherStateFromCA_24301 .specificOtherStateFromCA_24301 specificOtherStateFromCA_24301_every_paragraph (.byCA_24302 (⟨true, 125, 125, 125, ⟨true, .insured, true, true, 125⟩⟩))
  | .byCA_6352 => interpretationOf library specificOtherStateFromCA_24301Code specificOtherStateFromCA_24301Plan
      .specificOtherStateFromCA_24301 .specificOtherStateFromCA_24301 specificOtherStateFromCA_24301_every_paragraph (.byCA_6352 ((.superiorLaw true)))
  | .byCA_6354 => interpretationOf library specificOtherStateFromCA_24301Code specificOtherStateFromCA_24301Plan
      .specificOtherStateFromCA_24301 .specificOtherStateFromCA_24301 specificOtherStateFromCA_24301_every_paragraph (.byCA_6354 ((.calGold true)))
  | .byCA_6356 => interpretationOf library specificOtherStateFromCA_24301Code specificOtherStateFromCA_24301Plan
      .specificOtherStateFromCA_24301 .specificOtherStateFromCA_24301 specificOtherStateFromCA_24301_every_paragraph (.byCA_6356 ((.builderVessel true 9990)))
  | .byCA_6357 => interpretationOf library specificOtherStateFromCA_24301Code specificOtherStateFromCA_24301Plan
      .specificOtherStateFromCA_24301 .specificOtherStateFromCA_24301 specificOtherStateFromCA_24301_every_paragraph (.byCA_6357 ((.aircraftFuel true true)))
  | .byCA_6358_2 => interpretationOf library specificOtherStateFromCA_24301Code specificOtherStateFromCA_24301Plan
      .specificOtherStateFromCA_24301 .specificOtherStateFromCA_24301 specificOtherStateFromCA_24301_every_paragraph (.byCA_6358_2 ((.litter true true)))
  | .byCA_6358_4 => interpretationOf library specificOtherStateFromCA_24301Code specificOtherStateFromCA_24301Plan
      .specificOtherStateFromCA_24301 .specificOtherStateFromCA_24301 specificOtherStateFromCA_24301_every_paragraph (.byCA_6358_4 ((.additive true true)))
  | .byCA_6359_1 => interpretationOf library specificOtherStateFromCA_24301Code specificOtherStateFromCA_24301Plan
      .specificOtherStateFromCA_24301 .specificOtherStateFromCA_24301 specificOtherStateFromCA_24301_every_paragraph (.byCA_6359_1 ((.air true true true true)))
  | .byCA_6359_3 => interpretationOf library specificOtherStateFromCA_24301Code specificOtherStateFromCA_24301Plan
      .specificOtherStateFromCA_24301 .specificOtherStateFromCA_24301 specificOtherStateFromCA_24301_every_paragraph (.byCA_6359_3 ((.flag true true true)))
  | .byCA_6359_7 => interpretationOf library specificOtherStateFromCA_24301Code specificOtherStateFromCA_24301Plan
      .specificOtherStateFromCA_24301 .specificOtherStateFromCA_24301 specificOtherStateFromCA_24301_every_paragraph (.byCA_6359_7 ((true, true)))
  | .byCA_6360_1 => interpretationOf library specificOtherStateFromCA_24301Code specificOtherStateFromCA_24301Plan
      .specificOtherStateFromCA_24301 .specificOtherStateFromCA_24301 specificOtherStateFromCA_24301_every_paragraph (.byCA_6360_1 ((.lapelPin true true)))
  | .byCA_6360 => interpretationOf library specificOtherStateFromCA_24301Code specificOtherStateFromCA_24301Plan
      .specificOtherStateFromCA_24301 .specificOtherStateFromCA_24301 specificOtherStateFromCA_24301_every_paragraph (.byCA_6360 ((.warBracelet true true true)))
  | .byCA_6361_5 => interpretationOf library specificOtherStateFromCA_24301Code specificOtherStateFromCA_24301Plan
      .specificOtherStateFromCA_24301 .specificOtherStateFromCA_24301 specificOtherStateFromCA_24301_every_paragraph (.byCA_6361_5 ((.yearbook true true)))
  | .byCA_6362_3 => interpretationOf library specificOtherStateFromCA_24301Code specificOtherStateFromCA_24301Plan
      .specificOtherStateFromCA_24301 .specificOtherStateFromCA_24301 specificOtherStateFromCA_24301_every_paragraph (.byCA_6362_3 ((.subscription true 125 125)))
  | .byCA_6363_2 => interpretationOf library specificOtherStateFromCA_24301Code specificOtherStateFromCA_24301Plan
      .specificOtherStateFromCA_24301 .specificOtherStateFromCA_24301 specificOtherStateFromCA_24301_every_paragraph (.byCA_6363_2 ((.shelter true true 1)))
  | .byCA_6363_7 => interpretationOf library specificOtherStateFromCA_24301Code specificOtherStateFromCA_24301Plan
      .specificOtherStateFromCA_24301 .specificOtherStateFromCA_24301 specificOtherStateFromCA_24301_every_paragraph (.byCA_6363_7 ((.delivered true true)))
  | .byCA_6363_8 => interpretationOf library specificOtherStateFromCA_24301Code specificOtherStateFromCA_24301Plan
      .specificOtherStateFromCA_24301 .specificOtherStateFromCA_24301 specificOtherStateFromCA_24301_every_paragraph (.byCA_6363_8 ((.veteran true true true)))
  | .byCA_6366_5 => interpretationOf library specificOtherStateFromCA_24301Code specificOtherStateFromCA_24301Plan
      .specificOtherStateFromCA_24301 .specificOtherStateFromCA_24301 specificOtherStateFromCA_24301_every_paragraph (.byCA_6366_5 ((.species true true)))

def catalog : List Code := [
  .byUS_5854, .byCA_7238, .byCA_7282, .byCA_7284_2, .byCA_7284_4,
  .byCA_7287_9, .byCA_7288_5, .byCA_2203, .byCA_2208_5, .byCA_2208,
  .byCA_7202_8, .byCA_75_13, .byCA_75_14, .byCA_75_20, .byCA_75_22,
  .byCA_75_32, .byCA_75_71, .byCA_75_7, .byUS_442, .byUS_64,
  .byUS_65, .byUS_1501, .byUS_612, .byUS_581, .byUS_722,
  .byUS_723, .byUS_741, .byUS_742, .byUS_753, .byUS_2002,
  .byUS_2203, .byUS_878, .byUS_78, .byUS_82, .byUS_671,
  .byUS_1461, .byUS_1462, .byCA_24632, .byCA_24633, .byCA_17131_13,
  .byCA_17131_14, .byCA_17131_18, .byCA_17131_9, .byCA_17132_1, .byCA_17132_7,
  .byCA_17141_1, .byCA_17153_5, .byCA_17155_5, .byCA_17156_5, .byCA_17157,
  .byCA_24315, .byCA_17134, .byCA_17005, .byCA_17007, .byCA_17009,
  .byCA_17011, .byCA_17017, .byCA_17018, .byCA_17019, .byCA_17020_5,
  .byCA_17026, .byCA_17030, .byCA_17031, .byCA_17033, .byCA_23032,
  .byCA_23034, .byCA_23049_1, .byCA_23049_2, .byCA_23054, .byCA_23055,
  .byCA_23057, .byCA_17133, .byCA_17273, .byCA_17299_8, .byCA_24447,
  .byCA_17851_5, .byCA_17853, .byCA_17854, .byCA_17131_6, .byCA_17146,
  .byCA_17154, .byCA_24870, .byCA_24874, .byCA_6006_3, .byCA_6023,
  .byCA_6024, .byCA_6094_1, .byCA_24301, .byCA_17087_6, .byCA_24272_2,
  .byCA_24276, .byCA_18155, .byCA_24323, .byCA_24442_5, .byCA_24302,
  .byCA_6352, .byCA_6354, .byCA_6356, .byCA_6357, .byCA_6358_2,
  .byCA_6358_4, .byCA_6359_1, .byCA_6359_3, .byCA_6359_7, .byCA_6360_1,
  .byCA_6360, .byCA_6361_5, .byCA_6362_3, .byCA_6363_2, .byCA_6363_7,
  .byCA_6363_8, .byCA_6366_5]
end TaxLaw.SingleDecisionsSpecificLevyLaw
