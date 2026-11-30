import TaxLaw.SectionDecisionsEnactPreparersRules
namespace TaxLaw.SectionDecisionsEnactPreparersLaw
open Lean
open TaxLaw.SectionDecisionsLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def enactPreparersCode : EnactPreparersInput → Code
  | .readCA_19177 .. => .readCA_19177
  | .readCA_19181 .. => .readCA_19181
  | .readUS_6685 .. => .readUS_6685
  | .readUS_6686 .. => .readUS_6686
  | .readUS_6690 .. => .readUS_6690
  | .readUS_6692 .. => .readUS_6692
  | .readUS_6720B .. => .readUS_6720B

theorem enactPreparers_every_paragraph (x : EnactPreparersInput) :
    coveredRows (enactPreparersPlan x) (enactPreparersCode x).words ∧
    consequence ⟨enactPreparersCode x,some true,.enactPreparers x⟩ = .effect (.enactPreparers (decidePlan (enactPreparersPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactProcedureCode : EnactProcedureInput → Code
  | .readCA_11202 .. => .readCA_11202
  | .readCA_11205 .. => .readCA_11205
  | .readCA_11523 .. => .readCA_11523
  | .readCA_11574_5 .. => .readCA_11574_5
  | .readCA_13616 .. => .readCA_13616
  | .readCA_16701 .. => .readCA_16701
  | .readCA_2927_6 .. => .readCA_2927_6
  | .readCA_30002 .. => .readCA_30002
  | .readCA_30013 .. => .readCA_30013
  | .readCA_30214 .. => .readCA_30214
  | .readCA_32006 .. => .readCA_32006
  | .readCA_32415 .. => .readCA_32415
  | .readCA_32556 .. => .readCA_32556
  | .readCA_38604 .. => .readCA_38604
  | .readCA_38804 .. => .readCA_38804
  | .readCA_40002 .. => .readCA_40002
  | .readCA_40114 .. => .readCA_40114
  | .readCA_40177_3 .. => .readCA_40177_3
  | .readCA_40177_4 .. => .readCA_40177_4
  | .readCA_40188 .. => .readCA_40188
  | .readCA_41002 .. => .readCA_41002
  | .readCA_41005 .. => .readCA_41005
  | .readCA_41103 .. => .readCA_41103
  | .readCA_41143_8 .. => .readCA_41143_8
  | .readCA_43004 .. => .readCA_43004
  | .readCA_43009 .. => .readCA_43009
  | .readCA_43054 .. => .readCA_43054
  | .readCA_43056 .. => .readCA_43056

theorem enactProcedure_every_paragraph (x : EnactProcedureInput) :
    coveredRows (enactProcedurePlan x) (enactProcedureCode x).words ∧
    consequence ⟨enactProcedureCode x,some true,.enactProcedure x⟩ = .effect (.enactProcedure (decidePlan (enactProcedurePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactProcedureFromCA_43057Code : EnactProcedureFromCA_43057Input → Code
  | .readCA_43057 .. => .readCA_43057
  | .readCA_43453 .. => .readCA_43453
  | .readCA_43475 .. => .readCA_43475
  | .readCA_43604 .. => .readCA_43604
  | .readCA_43607 .. => .readCA_43607
  | .readCA_45004 .. => .readCA_45004
  | .readCA_45008 .. => .readCA_45008
  | .readCA_45653 .. => .readCA_45653
  | .readCA_45705 .. => .readCA_45705
  | .readCA_45953 .. => .readCA_45953
  | .readCA_46004 .. => .readCA_46004
  | .readCA_46453 .. => .readCA_46453
  | .readCA_46504 .. => .readCA_46504
  | .readCA_46525 .. => .readCA_46525
  | .readCA_46703 .. => .readCA_46703
  | .readCA_46706 .. => .readCA_46706
  | .readCA_50104 .. => .readCA_50104
  | .readCA_5302 .. => .readCA_5302
  | .readCA_55223 .. => .readCA_55223
  | .readCA_55245 .. => .readCA_55245
  | .readCA_55263 .. => .readCA_55263
  | .readCA_5702 .. => .readCA_5702
  | .readCA_60132 .. => .readCA_60132
  | .readCA_60152 .. => .readCA_60152
  | .readCA_60162 .. => .readCA_60162
  | .readCA_60365 .. => .readCA_60365
  | .readCA_60473 .. => .readCA_60473
  | .readCA_60708 .. => .readCA_60708

theorem enactProcedureFromCA_43057_every_paragraph (x : EnactProcedureFromCA_43057Input) :
    coveredRows (enactProcedureFromCA_43057Plan x) (enactProcedureFromCA_43057Code x).words ∧
    consequence ⟨enactProcedureFromCA_43057Code x,some true,.enactProcedureFromCA_43057 x⟩ = .effect (.enactProcedureFromCA_43057 (decidePlan (enactProcedureFromCA_43057Plan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactProcedureFromCA_61001Code : EnactProcedureFromCA_61001Input → Code
  | .readCA_61001 .. => .readCA_61001
  | .readCA_7302 .. => .readCA_7302
  | .readCA_7731 .. => .readCA_7731
  | .readCA_8406 .. => .readCA_8406
  | .readCA_8602 .. => .readCA_8602
  | .readCA_8609 .. => .readCA_8609
  | .readCA_9023 .. => .readCA_9023
  | .readCA_9173_6 .. => .readCA_9173_6
  | .readCA_9355 .. => .readCA_9355
  | .readCA_17002 .. => .readCA_17002
  | .readCA_17028 .. => .readCA_17028
  | .readCA_23030 .. => .readCA_23030
  | .readCA_23052 .. => .readCA_23052
  | .readCA_30401 .. => .readCA_30401
  | .readCA_38614 .. => .readCA_38614
  | .readCA_38617 .. => .readCA_38617
  | .readCA_40128 .. => .readCA_40128
  | .readCA_40131 .. => .readCA_40131
  | .readCA_6002 .. => .readCA_6002
  | .readCA_6017 .. => .readCA_6017
  | .readCA_6487_1 .. => .readCA_6487_1
  | .readCA_6514_1 .. => .readCA_6514_1
  | .readCA_6832_5 .. => .readCA_6832_5
  | .readCA_6902_3 .. => .readCA_6902_3
  | .readCA_6905 .. => .readCA_6905
  | .readCA_6931 .. => .readCA_6931
  | .readCA_6932 .. => .readCA_6932
  | .readCA_6934 .. => .readCA_6934

theorem enactProcedureFromCA_61001_every_paragraph (x : EnactProcedureFromCA_61001Input) :
    coveredRows (enactProcedureFromCA_61001Plan x) (enactProcedureFromCA_61001Code x).words ∧
    consequence ⟨enactProcedureFromCA_61001Code x,some true,.enactProcedureFromCA_61001 x⟩ = .effect (.enactProcedureFromCA_61001 (decidePlan (enactProcedureFromCA_61001Plan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactProcedureFromCA_6935Code : EnactProcedureFromCA_6935Input → Code
  | .readCA_6935 .. => .readCA_6935
  | .readCA_6936 .. => .readCA_6936
  | .readCA_6937 .. => .readCA_6937
  | .readCA_7058 .. => .readCA_7058
  | .readCA_7082 .. => .readCA_7082
  | .readCA_7095 .. => .readCA_7095

theorem enactProcedureFromCA_6935_every_paragraph (x : EnactProcedureFromCA_6935Input) :
    coveredRows (enactProcedureFromCA_6935Plan x) (enactProcedureFromCA_6935Code x).words ∧
    consequence ⟨enactProcedureFromCA_6935Code x,some true,.enactProcedureFromCA_6935 x⟩ = .effect (.enactProcedureFromCA_6935 (decidePlan (enactProcedureFromCA_6935Plan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .readCA_19177 => interpretationOf library enactPreparersCode enactPreparersPlan
      .enactPreparers .enactPreparers enactPreparers_every_paragraph (.readCA_19177 (⟨true, true, 125, true, 125, 125, true, 125⟩))
  | .readCA_19181 => interpretationOf library enactPreparersCode enactPreparersPlan
      .enactPreparers .enactPreparers enactPreparers_every_paragraph (.readCA_19181 ((125, none)))
  | .readUS_6685 => interpretationOf library enactPreparersCode enactPreparersPlan
      .enactPreparers .enactPreparers enactPreparers_every_paragraph (.readUS_6685 (⟨true, true, true, 125⟩))
  | .readUS_6686 => interpretationOf library enactPreparersCode enactPreparersPlan
      .enactPreparers .enactPreparers enactPreparers_every_paragraph (.readUS_6686 ((125, 125)))
  | .readUS_6690 => interpretationOf library enactPreparersCode enactPreparersPlan
      .enactPreparers .enactPreparers enactPreparers_every_paragraph (.readUS_6690 (⟨true, true, true, 125⟩))
  | .readUS_6692 => interpretationOf library enactPreparersCode enactPreparersPlan
      .enactPreparers .enactPreparers enactPreparers_every_paragraph (.readUS_6692 (⟨true, true, false, 125⟩))
  | .readUS_6720B => interpretationOf library enactPreparersCode enactPreparersPlan
      .enactPreparers .enactPreparers enactPreparers_every_paragraph (.readUS_6720B ((⟨2025, 5, 15⟩, (true, true))))
  | .readCA_11202 => interpretationOf library enactProcedureCode enactProcedurePlan
      .enactProcedure .enactProcedure enactProcedure_every_paragraph (.readCA_11202 (false))
  | .readCA_11205 => interpretationOf library enactProcedureCode enactProcedurePlan
      .enactProcedure .enactProcedure enactProcedure_every_paragraph (.readCA_11205 ((true, true)))
  | .readCA_11523 => interpretationOf library enactProcedureCode enactProcedurePlan
      .enactProcedure .enactProcedure enactProcedure_every_paragraph (.readCA_11523 ((true, true)))
  | .readCA_11574_5 => interpretationOf library enactProcedureCode enactProcedurePlan
      .enactProcedure .enactProcedure enactProcedure_every_paragraph (.readCA_11574_5 (true))
  | .readCA_13616 => interpretationOf library enactProcedureCode enactProcedurePlan
      .enactProcedure .enactProcedure enactProcedure_every_paragraph (.readCA_13616 (125))
  | .readCA_16701 => interpretationOf library enactProcedureCode enactProcedurePlan
      .enactProcedure .enactProcedure enactProcedure_every_paragraph (.readCA_16701 (false))
  | .readCA_2927_6 => interpretationOf library enactProcedureCode enactProcedurePlan
      .enactProcedure .enactProcedure enactProcedure_every_paragraph (.readCA_2927_6 (⟨125, 125, 125, true, true⟩))
  | .readCA_30002 => interpretationOf library enactProcedureCode enactProcedurePlan
      .enactProcedure .enactProcedure enactProcedure_every_paragraph (.readCA_30002 (false))
  | .readCA_30013 => interpretationOf library enactProcedureCode enactProcedurePlan
      .enactProcedure .enactProcedure enactProcedure_every_paragraph (.readCA_30013 ((true, true)))
  | .readCA_30214 => interpretationOf library enactProcedureCode enactProcedurePlan
      .enactProcedure .enactProcedure enactProcedure_every_paragraph (.readCA_30214 (.unit))
  | .readCA_32006 => interpretationOf library enactProcedureCode enactProcedurePlan
      .enactProcedure .enactProcedure enactProcedure_every_paragraph (.readCA_32006 (true))
  | .readCA_32415 => interpretationOf library enactProcedureCode enactProcedurePlan
      .enactProcedure .enactProcedure enactProcedure_every_paragraph (.readCA_32415 (true))
  | .readCA_32556 => interpretationOf library enactProcedureCode enactProcedurePlan
      .enactProcedure .enactProcedure enactProcedure_every_paragraph (.readCA_32556 ((⟨2025, 5, 15⟩, none)))
  | .readCA_38604 => interpretationOf library enactProcedureCode enactProcedurePlan
      .enactProcedure .enactProcedure enactProcedure_every_paragraph (.readCA_38604 (true))
  | .readCA_38804 => interpretationOf library enactProcedureCode enactProcedurePlan
      .enactProcedure .enactProcedure enactProcedure_every_paragraph (.readCA_38804 ((⟨2025, 5, 15⟩, none)))
  | .readCA_40002 => interpretationOf library enactProcedureCode enactProcedurePlan
      .enactProcedure .enactProcedure enactProcedure_every_paragraph (.readCA_40002 (false))
  | .readCA_40114 => interpretationOf library enactProcedureCode enactProcedurePlan
      .enactProcedure .enactProcedure enactProcedure_every_paragraph (.readCA_40114 (true))
  | .readCA_40177_3 => interpretationOf library enactProcedureCode enactProcedurePlan
      .enactProcedure .enactProcedure enactProcedure_every_paragraph (.readCA_40177_3 (.unit))
  | .readCA_40177_4 => interpretationOf library enactProcedureCode enactProcedurePlan
      .enactProcedure .enactProcedure enactProcedure_every_paragraph (.readCA_40177_4 (⟨false, false, false, false, 125, 125, ⟨2025, 5, 15⟩⟩))
  | .readCA_40188 => interpretationOf library enactProcedureCode enactProcedurePlan
      .enactProcedure .enactProcedure enactProcedure_every_paragraph (.readCA_40188 ((⟨2025, 5, 15⟩, none)))
  | .readCA_41002 => interpretationOf library enactProcedureCode enactProcedurePlan
      .enactProcedure .enactProcedure enactProcedure_every_paragraph (.readCA_41002 (false))
  | .readCA_41005 => interpretationOf library enactProcedureCode enactProcedurePlan
      .enactProcedure .enactProcedure enactProcedure_every_paragraph (.readCA_41005 ((true, true)))
  | .readCA_41103 => interpretationOf library enactProcedureCode enactProcedurePlan
      .enactProcedure .enactProcedure enactProcedure_every_paragraph (.readCA_41103 (true))
  | .readCA_41143_8 => interpretationOf library enactProcedureCode enactProcedurePlan
      .enactProcedure .enactProcedure enactProcedure_every_paragraph (.readCA_41143_8 ((⟨2025, 5, 15⟩, none)))
  | .readCA_43004 => interpretationOf library enactProcedureCode enactProcedurePlan
      .enactProcedure .enactProcedure enactProcedure_every_paragraph (.readCA_43004 (true))
  | .readCA_43009 => interpretationOf library enactProcedureCode enactProcedurePlan
      .enactProcedure .enactProcedure enactProcedure_every_paragraph (.readCA_43009 ((true, true)))
  | .readCA_43054 => interpretationOf library enactProcedureCode enactProcedurePlan
      .enactProcedure .enactProcedure enactProcedure_every_paragraph (.readCA_43054 ("25205.6"))
  | .readCA_43056 => interpretationOf library enactProcedureCode enactProcedurePlan
      .enactProcedure .enactProcedure enactProcedure_every_paragraph (.readCA_43056 ("105190"))
  | .readCA_43057 => interpretationOf library enactProcedureFromCA_43057Code enactProcedureFromCA_43057Plan
      .enactProcedureFromCA_43057 .enactProcedureFromCA_43057 enactProcedureFromCA_43057_every_paragraph (.readCA_43057 ("105310"))
  | .readCA_43453 => interpretationOf library enactProcedureFromCA_43057Code enactProcedureFromCA_43057Plan
      .enactProcedureFromCA_43057 .enactProcedureFromCA_43057 enactProcedureFromCA_43057_every_paragraph (.readCA_43453 (true))
  | .readCA_43475 => interpretationOf library enactProcedureFromCA_43057Code enactProcedureFromCA_43057Plan
      .enactProcedureFromCA_43057 .enactProcedureFromCA_43057 enactProcedureFromCA_43057_every_paragraph (.readCA_43475 (true))
  | .readCA_43604 => interpretationOf library enactProcedureFromCA_43057Code enactProcedureFromCA_43057Plan
      .enactProcedureFromCA_43057 .enactProcedureFromCA_43057 enactProcedureFromCA_43057_every_paragraph (.readCA_43604 (true))
  | .readCA_43607 => interpretationOf library enactProcedureFromCA_43057Code enactProcedureFromCA_43057Plan
      .enactProcedureFromCA_43057 .enactProcedureFromCA_43057 enactProcedureFromCA_43057_every_paragraph (.readCA_43607 ((⟨2025, 5, 15⟩, none)))
  | .readCA_45004 => interpretationOf library enactProcedureFromCA_43057Code enactProcedureFromCA_43057Plan
      .enactProcedureFromCA_43057 .enactProcedureFromCA_43057 enactProcedureFromCA_43057_every_paragraph (.readCA_45004 (true))
  | .readCA_45008 => interpretationOf library enactProcedureFromCA_43057Code enactProcedureFromCA_43057Plan
      .enactProcedureFromCA_43057 .enactProcedureFromCA_43057 enactProcedureFromCA_43057_every_paragraph (.readCA_45008 ((true, true)))
  | .readCA_45653 => interpretationOf library enactProcedureFromCA_43057Code enactProcedureFromCA_43057Plan
      .enactProcedureFromCA_43057 .enactProcedureFromCA_43057 enactProcedureFromCA_43057_every_paragraph (.readCA_45653 (true))
  | .readCA_45705 => interpretationOf library enactProcedureFromCA_43057Code enactProcedureFromCA_43057Plan
      .enactProcedureFromCA_43057 .enactProcedureFromCA_43057 enactProcedureFromCA_43057_every_paragraph (.readCA_45705 (true))
  | .readCA_45953 => interpretationOf library enactProcedureFromCA_43057Code enactProcedureFromCA_43057Plan
      .enactProcedureFromCA_43057 .enactProcedureFromCA_43057 enactProcedureFromCA_43057_every_paragraph (.readCA_45953 (true))
  | .readCA_46004 => interpretationOf library enactProcedureFromCA_43057Code enactProcedureFromCA_43057Plan
      .enactProcedureFromCA_43057 .enactProcedureFromCA_43057 enactProcedureFromCA_43057_every_paragraph (.readCA_46004 (true))
  | .readCA_46453 => interpretationOf library enactProcedureFromCA_43057Code enactProcedureFromCA_43057Plan
      .enactProcedureFromCA_43057 .enactProcedureFromCA_43057 enactProcedureFromCA_43057_every_paragraph (.readCA_46453 ((true, true)))
  | .readCA_46504 => interpretationOf library enactProcedureFromCA_43057Code enactProcedureFromCA_43057Plan
      .enactProcedureFromCA_43057 .enactProcedureFromCA_43057 enactProcedureFromCA_43057_every_paragraph (.readCA_46504 (true))
  | .readCA_46525 => interpretationOf library enactProcedureFromCA_43057Code enactProcedureFromCA_43057Plan
      .enactProcedureFromCA_43057 .enactProcedureFromCA_43057 enactProcedureFromCA_43057_every_paragraph (.readCA_46525 (true))
  | .readCA_46703 => interpretationOf library enactProcedureFromCA_43057Code enactProcedureFromCA_43057Plan
      .enactProcedureFromCA_43057 .enactProcedureFromCA_43057 enactProcedureFromCA_43057_every_paragraph (.readCA_46703 (true))
  | .readCA_46706 => interpretationOf library enactProcedureFromCA_43057Code enactProcedureFromCA_43057Plan
      .enactProcedureFromCA_43057 .enactProcedureFromCA_43057 enactProcedureFromCA_43057_every_paragraph (.readCA_46706 ((⟨2025, 5, 15⟩, none)))
  | .readCA_50104 => interpretationOf library enactProcedureFromCA_43057Code enactProcedureFromCA_43057Plan
      .enactProcedureFromCA_43057 .enactProcedureFromCA_43057 enactProcedureFromCA_43057_every_paragraph (.readCA_50104 (true))
  | .readCA_5302 => interpretationOf library enactProcedureFromCA_43057Code enactProcedureFromCA_43057Plan
      .enactProcedureFromCA_43057 .enactProcedureFromCA_43057 enactProcedureFromCA_43057_every_paragraph (.readCA_5302 (false))
  | .readCA_55223 => interpretationOf library enactProcedureFromCA_43057Code enactProcedureFromCA_43057Plan
      .enactProcedureFromCA_43057 .enactProcedureFromCA_43057 enactProcedureFromCA_43057_every_paragraph (.readCA_55223 (true))
  | .readCA_55245 => interpretationOf library enactProcedureFromCA_43057Code enactProcedureFromCA_43057Plan
      .enactProcedureFromCA_43057 .enactProcedureFromCA_43057 enactProcedureFromCA_43057_every_paragraph (.readCA_55245 (true))
  | .readCA_55263 => interpretationOf library enactProcedureFromCA_43057Code enactProcedureFromCA_43057Plan
      .enactProcedureFromCA_43057 .enactProcedureFromCA_43057 enactProcedureFromCA_43057_every_paragraph (.readCA_55263 ("55263(a)"))
  | .readCA_5702 => interpretationOf library enactProcedureFromCA_43057Code enactProcedureFromCA_43057Plan
      .enactProcedureFromCA_43057 .enactProcedureFromCA_43057 enactProcedureFromCA_43057_every_paragraph (.readCA_5702 (false))
  | .readCA_60132 => interpretationOf library enactProcedureFromCA_43057Code enactProcedureFromCA_43057Plan
      .enactProcedureFromCA_43057 .enactProcedureFromCA_43057 enactProcedureFromCA_43057_every_paragraph (.readCA_60132 (true))
  | .readCA_60152 => interpretationOf library enactProcedureFromCA_43057Code enactProcedureFromCA_43057Plan
      .enactProcedureFromCA_43057 .enactProcedureFromCA_43057 enactProcedureFromCA_43057_every_paragraph (.readCA_60152 (true))
  | .readCA_60162 => interpretationOf library enactProcedureFromCA_43057Code enactProcedureFromCA_43057Plan
      .enactProcedureFromCA_43057 .enactProcedureFromCA_43057 enactProcedureFromCA_43057_every_paragraph (.readCA_60162 (true))
  | .readCA_60365 => interpretationOf library enactProcedureFromCA_43057Code enactProcedureFromCA_43057Plan
      .enactProcedureFromCA_43057 .enactProcedureFromCA_43057 enactProcedureFromCA_43057_every_paragraph (.readCA_60365 (.unit))
  | .readCA_60473 => interpretationOf library enactProcedureFromCA_43057Code enactProcedureFromCA_43057Plan
      .enactProcedureFromCA_43057 .enactProcedureFromCA_43057 enactProcedureFromCA_43057_every_paragraph (.readCA_60473 ((true, true)))
  | .readCA_60708 => interpretationOf library enactProcedureFromCA_43057Code enactProcedureFromCA_43057Plan
      .enactProcedureFromCA_43057 .enactProcedureFromCA_43057 enactProcedureFromCA_43057_every_paragraph (.readCA_60708 ((⟨2025, 5, 15⟩, none)))
  | .readCA_61001 => interpretationOf library enactProcedureFromCA_61001Code enactProcedureFromCA_61001Plan
      .enactProcedureFromCA_61001 .enactProcedureFromCA_61001 enactProcedureFromCA_61001_every_paragraph (.readCA_61001 (false))
  | .readCA_7302 => interpretationOf library enactProcedureFromCA_61001Code enactProcedureFromCA_61001Plan
      .enactProcedureFromCA_61001 .enactProcedureFromCA_61001 enactProcedureFromCA_61001_every_paragraph (.readCA_7302 (false))
  | .readCA_7731 => interpretationOf library enactProcedureFromCA_61001Code enactProcedureFromCA_61001Plan
      .enactProcedureFromCA_61001 .enactProcedureFromCA_61001 enactProcedureFromCA_61001_every_paragraph (.readCA_7731 (.unit))
  | .readCA_8406 => interpretationOf library enactProcedureFromCA_61001Code enactProcedureFromCA_61001Plan
      .enactProcedureFromCA_61001 .enactProcedureFromCA_61001 enactProcedureFromCA_61001_every_paragraph (.readCA_8406 ((⟨2025, 5, 15⟩, none)))
  | .readCA_8602 => interpretationOf library enactProcedureFromCA_61001Code enactProcedureFromCA_61001Plan
      .enactProcedureFromCA_61001 .enactProcedureFromCA_61001 enactProcedureFromCA_61001_every_paragraph (.readCA_8602 (false))
  | .readCA_8609 => interpretationOf library enactProcedureFromCA_61001Code enactProcedureFromCA_61001Plan
      .enactProcedureFromCA_61001 .enactProcedureFromCA_61001 enactProcedureFromCA_61001_every_paragraph (.readCA_8609 ((true, true)))
  | .readCA_9023 => interpretationOf library enactProcedureFromCA_61001Code enactProcedureFromCA_61001Plan
      .enactProcedureFromCA_61001 .enactProcedureFromCA_61001 enactProcedureFromCA_61001_every_paragraph (.readCA_9023 ((true, true)))
  | .readCA_9173_6 => interpretationOf library enactProcedureFromCA_61001Code enactProcedureFromCA_61001Plan
      .enactProcedureFromCA_61001 .enactProcedureFromCA_61001 enactProcedureFromCA_61001_every_paragraph (.readCA_9173_6 (true))
  | .readCA_9355 => interpretationOf library enactProcedureFromCA_61001Code enactProcedureFromCA_61001Plan
      .enactProcedureFromCA_61001 .enactProcedureFromCA_61001 enactProcedureFromCA_61001_every_paragraph (.readCA_9355 ((⟨2025, 5, 15⟩, none)))
  | .readCA_17002 => interpretationOf library enactProcedureFromCA_61001Code enactProcedureFromCA_61001Plan
      .enactProcedureFromCA_61001 .enactProcedureFromCA_61001 enactProcedureFromCA_61001_every_paragraph (.readCA_17002 (false))
  | .readCA_17028 => interpretationOf library enactProcedureFromCA_61001Code enactProcedureFromCA_61001Plan
      .enactProcedureFromCA_61001 .enactProcedureFromCA_61001 enactProcedureFromCA_61001_every_paragraph (.readCA_17028 (true))
  | .readCA_23030 => interpretationOf library enactProcedureFromCA_61001Code enactProcedureFromCA_61001Plan
      .enactProcedureFromCA_61001 .enactProcedureFromCA_61001 enactProcedureFromCA_61001_every_paragraph (.readCA_23030 (false))
  | .readCA_23052 => interpretationOf library enactProcedureFromCA_61001Code enactProcedureFromCA_61001Plan
      .enactProcedureFromCA_61001 .enactProcedureFromCA_61001 enactProcedureFromCA_61001_every_paragraph (.readCA_23052 (true))
  | .readCA_30401 => interpretationOf library enactProcedureFromCA_61001Code enactProcedureFromCA_61001Plan
      .enactProcedureFromCA_61001 .enactProcedureFromCA_61001 enactProcedureFromCA_61001_every_paragraph (.readCA_30401 ((true, true)))
  | .readCA_38614 => interpretationOf library enactProcedureFromCA_61001Code enactProcedureFromCA_61001Plan
      .enactProcedureFromCA_61001 .enactProcedureFromCA_61001 enactProcedureFromCA_61001_every_paragraph (.readCA_38614 (⟨⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, none, true, true, 125, 125, 125⟩))
  | .readCA_38617 => interpretationOf library enactProcedureFromCA_61001Code enactProcedureFromCA_61001Plan
      .enactProcedureFromCA_61001 .enactProcedureFromCA_61001 enactProcedureFromCA_61001_every_paragraph (.readCA_38617 ((true, true)))
  | .readCA_40128 => interpretationOf library enactProcedureFromCA_61001Code enactProcedureFromCA_61001Plan
      .enactProcedureFromCA_61001 .enactProcedureFromCA_61001 enactProcedureFromCA_61001_every_paragraph (.readCA_40128 (⟨⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, none, true, true, 125, 125, 125⟩))
  | .readCA_40131 => interpretationOf library enactProcedureFromCA_61001Code enactProcedureFromCA_61001Plan
      .enactProcedureFromCA_61001 .enactProcedureFromCA_61001 enactProcedureFromCA_61001_every_paragraph (.readCA_40131 ((true, true)))
  | .readCA_6002 => interpretationOf library enactProcedureFromCA_61001Code enactProcedureFromCA_61001Plan
      .enactProcedureFromCA_61001 .enactProcedureFromCA_61001 enactProcedureFromCA_61001_every_paragraph (.readCA_6002 (false))
  | .readCA_6017 => interpretationOf library enactProcedureFromCA_61001Code enactProcedureFromCA_61001Plan
      .enactProcedureFromCA_61001 .enactProcedureFromCA_61001 enactProcedureFromCA_61001_every_paragraph (.readCA_6017 ((true, true)))
  | .readCA_6487_1 => interpretationOf library enactProcedureFromCA_61001Code enactProcedureFromCA_61001Plan
      .enactProcedureFromCA_61001 .enactProcedureFromCA_61001 enactProcedureFromCA_61001_every_paragraph (.readCA_6487_1 ((true, (true, (true, ⟨2025, 5, 15⟩)))))
  | .readCA_6514_1 => interpretationOf library enactProcedureFromCA_61001Code enactProcedureFromCA_61001Plan
      .enactProcedureFromCA_61001 .enactProcedureFromCA_61001 enactProcedureFromCA_61001_every_paragraph (.readCA_6514_1 ((125, true)))
  | .readCA_6832_5 => interpretationOf library enactProcedureFromCA_61001Code enactProcedureFromCA_61001Plan
      .enactProcedureFromCA_61001 .enactProcedureFromCA_61001 enactProcedureFromCA_61001_every_paragraph (.readCA_6832_5 (⟨"6832", 5, 5, 5⟩))
  | .readCA_6902_3 => interpretationOf library enactProcedureFromCA_61001Code enactProcedureFromCA_61001Plan
      .enactProcedureFromCA_61001 .enactProcedureFromCA_61001 enactProcedureFromCA_61001_every_paragraph (.readCA_6902_3 (⟨true, ⟨2025,1,31⟩, ⟨2025,5,30⟩⟩))
  | .readCA_6905 => interpretationOf library enactProcedureFromCA_61001Code enactProcedureFromCA_61001Plan
      .enactProcedureFromCA_61001 .enactProcedureFromCA_61001 enactProcedureFromCA_61001_every_paragraph (.readCA_6905 (true))
  | .readCA_6931 => interpretationOf library enactProcedureFromCA_61001Code enactProcedureFromCA_61001Plan
      .enactProcedureFromCA_61001 .enactProcedureFromCA_61001 enactProcedureFromCA_61001_every_paragraph (.readCA_6931 ((true, true)))
  | .readCA_6932 => interpretationOf library enactProcedureFromCA_61001Code enactProcedureFromCA_61001Plan
      .enactProcedureFromCA_61001 .enactProcedureFromCA_61001 enactProcedureFromCA_61001_every_paragraph (.readCA_6932 (true))
  | .readCA_6934 => interpretationOf library enactProcedureFromCA_61001Code enactProcedureFromCA_61001Plan
      .enactProcedureFromCA_61001 .enactProcedureFromCA_61001 enactProcedureFromCA_61001_every_paragraph (.readCA_6934 (⟨⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, none, true, true, 125, 125, 125⟩))
  | .readCA_6935 => interpretationOf library enactProcedureFromCA_6935Code enactProcedureFromCA_6935Plan
      .enactProcedureFromCA_6935 .enactProcedureFromCA_6935 enactProcedureFromCA_6935_every_paragraph (.readCA_6935 (⟨true, 125, 125, 125⟩))
  | .readCA_6936 => interpretationOf library enactProcedureFromCA_6935Code enactProcedureFromCA_6935Plan
      .enactProcedureFromCA_6935 .enactProcedureFromCA_6935 enactProcedureFromCA_6935_every_paragraph (.readCA_6936 (⟨125, 125, (.some 125), (.some 125), 125⟩))
  | .readCA_6937 => interpretationOf library enactProcedureFromCA_6935Code enactProcedureFromCA_6935Plan
      .enactProcedureFromCA_6935 .enactProcedureFromCA_6935 enactProcedureFromCA_6935_every_paragraph (.readCA_6937 ((true, true)))
  | .readCA_7058 => interpretationOf library enactProcedureFromCA_6935Code enactProcedureFromCA_6935Plan
      .enactProcedureFromCA_6935 .enactProcedureFromCA_6935 enactProcedureFromCA_6935_every_paragraph (.readCA_7058 ((true, true)))
  | .readCA_7082 => interpretationOf library enactProcedureFromCA_6935Code enactProcedureFromCA_6935Plan
      .enactProcedureFromCA_6935 .enactProcedureFromCA_6935 enactProcedureFromCA_6935_every_paragraph (.readCA_7082 (false))
  | .readCA_7095 => interpretationOf library enactProcedureFromCA_6935Code enactProcedureFromCA_6935Plan
      .enactProcedureFromCA_6935 .enactProcedureFromCA_6935 enactProcedureFromCA_6935_every_paragraph (.readCA_7095 ((125, 125)))

def catalog : List Code := [
  .readCA_19177, .readCA_19181, .readUS_6685, .readUS_6686, .readUS_6690,
  .readUS_6692, .readUS_6720B, .readCA_11202, .readCA_11205, .readCA_11523,
  .readCA_11574_5, .readCA_13616, .readCA_16701, .readCA_2927_6, .readCA_30002,
  .readCA_30013, .readCA_30214, .readCA_32006, .readCA_32415, .readCA_32556,
  .readCA_38604, .readCA_38804, .readCA_40002, .readCA_40114, .readCA_40177_3,
  .readCA_40177_4, .readCA_40188, .readCA_41002, .readCA_41005, .readCA_41103,
  .readCA_41143_8, .readCA_43004, .readCA_43009, .readCA_43054, .readCA_43056,
  .readCA_43057, .readCA_43453, .readCA_43475, .readCA_43604, .readCA_43607,
  .readCA_45004, .readCA_45008, .readCA_45653, .readCA_45705, .readCA_45953,
  .readCA_46004, .readCA_46453, .readCA_46504, .readCA_46525, .readCA_46703,
  .readCA_46706, .readCA_50104, .readCA_5302, .readCA_55223, .readCA_55245,
  .readCA_55263, .readCA_5702, .readCA_60132, .readCA_60152, .readCA_60162,
  .readCA_60365, .readCA_60473, .readCA_60708, .readCA_61001, .readCA_7302,
  .readCA_7731, .readCA_8406, .readCA_8602, .readCA_8609, .readCA_9023,
  .readCA_9173_6, .readCA_9355, .readCA_17002, .readCA_17028, .readCA_23030,
  .readCA_23052, .readCA_30401, .readCA_38614, .readCA_38617, .readCA_40128,
  .readCA_40131, .readCA_6002, .readCA_6017, .readCA_6487_1, .readCA_6514_1,
  .readCA_6832_5, .readCA_6902_3, .readCA_6905, .readCA_6931, .readCA_6932,
  .readCA_6934, .readCA_6935, .readCA_6936, .readCA_6937, .readCA_7058,
  .readCA_7082, .readCA_7095]
end TaxLaw.SectionDecisionsEnactPreparersLaw
