import TaxLaw.SingleDecisionsSpecificTradeFromCA_6043Rules
namespace TaxLaw.SingleDecisionsSpecificTradeFromCA_6043Law
open Lean
open TaxLaw.SingleDecisionsLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def specificTradeFromCA_6043Code : SpecificTradeFromCA_6043Test → Code
  | .byCA_6043 .. => .byCA_6043
  | .byCA_6046 .. => .byCA_6046
  | .byCA_6391 .. => .byCA_6391
  | .byCA_6403 .. => .byCA_6403
  | .byCA_6407 .. => .byCA_6407
  | .byCA_6408 .. => .byCA_6408
  | .byCA_6409 .. => .byCA_6409
  | .byCA_32457 .. => .byCA_32457
  | .byCA_19731 .. => .byCA_19731
  | .byCA_19734 .. => .byCA_19734
  | .byCA_19738 .. => .byCA_19738
  | .byCA_7053 .. => .byCA_7053
  | .byCA_7054 .. => .byCA_7054
  | .byCA_7055 .. => .byCA_7055
  | .byCA_7071 .. => .byCA_7071
  | .byCA_7075 .. => .byCA_7075
  | .byCA_7076 .. => .byCA_7076
  | .byCA_7089 .. => .byCA_7089
  | .byCA_7098 .. => .byCA_7098
  | .byCA_7101_3 .. => .byCA_7101_3
  | .byCA_7101 .. => .byCA_7101
  | .byCA_7104_1 .. => .byCA_7104_1
  | .byCA_7153 .. => .byCA_7153
  | .byCA_7154 .. => .byCA_7154
  | .byCA_7176 .. => .byCA_7176

theorem specificTradeFromCA_6043_every_paragraph (x : SpecificTradeFromCA_6043Test) :
    coveredRows (specificTradeFromCA_6043Plan x) (specificTradeFromCA_6043Code x).words ∧
    consequence ⟨specificTradeFromCA_6043Code x,some true,.specificTradeFromCA_6043 x⟩ = .effect (.specificTradeFromCA_6043 (decidePlan (specificTradeFromCA_6043Plan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def specificTransportCode : SpecificTransportTest → Code
  | .byCA_11337 .. => .byCA_11337
  | .byCA_11651_5 .. => .byCA_11651_5
  | .byCA_40045 .. => .byCA_40045
  | .byCA_40046 .. => .byCA_40046

theorem specificTransport_every_paragraph (x : SpecificTransportTest) :
    coveredRows (specificTransportPlan x) (specificTransportCode x).words ∧
    consequence ⟨specificTransportCode x,some true,.specificTransport x⟩ = .effect (.specificTransport (decidePlan (specificTransportPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def specificValuationCode : SpecificValuationTest → Code
  | .byCA_1017 .. => .byCA_1017
  | .byCA_1018 .. => .byCA_1018
  | .byCA_1019 .. => .byCA_1019
  | .byCA_1020 .. => .byCA_1020
  | .byCA_1137 .. => .byCA_1137
  | .byCA_1139 .. => .byCA_1139
  | .byCA_1140 .. => .byCA_1140
  | .byCA_1141 .. => .byCA_1141
  | .byCA_402_5 .. => .byCA_402_5
  | .byCA_402_95 .. => .byCA_402_95
  | .byCA_402_9 .. => .byCA_402_9
  | .byCA_103 .. => .byCA_103
  | .byCA_107_10 .. => .byCA_107_10
  | .byCA_109 .. => .byCA_109
  | .byCA_110_5 .. => .byCA_110_5
  | .byCA_115 .. => .byCA_115
  | .byCA_117 .. => .byCA_117
  | .byCA_118 .. => .byCA_118
  | .byCA_121 .. => .byCA_121
  | .byCA_124 .. => .byCA_124
  | .byCA_155_3 .. => .byCA_155_3
  | .byCA_155 .. => .byCA_155
  | .byCA_156 .. => .byCA_156
  | .byCA_160 .. => .byCA_160
  | .byCA_162_5 .. => .byCA_162_5

theorem specificValuation_every_paragraph (x : SpecificValuationTest) :
    coveredRows (specificValuationPlan x) (specificValuationCode x).words ∧
    consequence ⟨specificValuationCode x,some true,.specificValuation x⟩ = .effect (.specificValuation (decidePlan (specificValuationPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def specificValuationFromCA_168_5Code : SpecificValuationFromCA_168_5Test → Code
  | .byCA_168_5 .. => .byCA_168_5
  | .byCA_172 .. => .byCA_172
  | .byCA_194_2 .. => .byCA_194_2
  | .byCA_194_3 .. => .byCA_194_3
  | .byCA_194_4 .. => .byCA_194_4
  | .byCA_194_5 .. => .byCA_194_5
  | .byCA_195_1 .. => .byCA_195_1
  | .byCA_223 .. => .byCA_223
  | .byCA_401_3 .. => .byCA_401_3
  | .byCA_401 .. => .byCA_401
  | .byCA_81 .. => .byCA_81
  | .byCA_82 .. => .byCA_82
  | .byCA_423_4 .. => .byCA_423_4
  | .byCA_5331 .. => .byCA_5331
  | .byCA_5332 .. => .byCA_5332
  | .byCA_5362 .. => .byCA_5362
  | .byCA_5703 .. => .byCA_5703
  | .byCA_5705 .. => .byCA_5705
  | .byCA_5717 .. => .byCA_5717
  | .byCA_5718 .. => .byCA_5718
  | .byCA_5741 .. => .byCA_5741

theorem specificValuationFromCA_168_5_every_paragraph (x : SpecificValuationFromCA_168_5Test) :
    coveredRows (specificValuationFromCA_168_5Plan x) (specificValuationFromCA_168_5Code x).words ∧
    consequence ⟨specificValuationFromCA_168_5Code x,some true,.specificValuationFromCA_168_5 x⟩ = .effect (.specificValuationFromCA_168_5 (decidePlan (specificValuationFromCA_168_5Plan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .byCA_6043 => interpretationOf library specificTradeFromCA_6043Code specificTradeFromCA_6043Plan
      .specificTradeFromCA_6043 .specificTradeFromCA_6043 specificTradeFromCA_6043_every_paragraph (.byCA_6043 (⟨true, true, (.cons .virtualCurrency []), (.cons .listing []), false, none, true, ⟨⟨⟨125, 125, 125⟩, ⟨125, 125, 125⟩⟩, ⟨⟨125, 125, 125⟩, ⟨125, 125, 125⟩⟩, true, (.onlyTradeShows 5 2025 true), true, true, true, true⟩, true, true, true⟩))
  | .byCA_6046 => interpretationOf library specificTradeFromCA_6043Code specificTradeFromCA_6043Plan
      .specificTradeFromCA_6043 .specificTradeFromCA_6043 specificTradeFromCA_6043_every_paragraph (.byCA_6046 (⟨true, true, (.cons .virtualCurrency []), (.cons .listing []), false, none, true, ⟨⟨⟨125, 125, 125⟩, ⟨125, 125, 125⟩⟩, ⟨⟨125, 125, 125⟩, ⟨125, 125, 125⟩⟩, true, (.onlyTradeShows 5 2025 true), true, true, true, true⟩, true, true, true⟩))
  | .byCA_6391 => interpretationOf library specificTradeFromCA_6043Code specificTradeFromCA_6043Plan
      .specificTradeFromCA_6043 .specificTradeFromCA_6043 specificTradeFromCA_6043_every_paragraph (.byCA_6391 (⟨⟨1965, 6, 30⟩, false, false⟩))
  | .byCA_6403 => interpretationOf library specificTradeFromCA_6043Code specificTradeFromCA_6043Plan
      .specificTradeFromCA_6043 .specificTradeFromCA_6043 specificTradeFromCA_6043_every_paragraph (.byCA_6403 (⟨true, true, true, true⟩))
  | .byCA_6407 => interpretationOf library specificTradeFromCA_6043Code specificTradeFromCA_6043Plan
      .specificTradeFromCA_6043 .specificTradeFromCA_6043 specificTradeFromCA_6043_every_paragraph (.byCA_6407 (⟨⟨1965, 6, 30⟩, false, false⟩))
  | .byCA_6408 => interpretationOf library specificTradeFromCA_6043Code specificTradeFromCA_6043Plan
      .specificTradeFromCA_6043 .specificTradeFromCA_6043 specificTradeFromCA_6043_every_paragraph (.byCA_6408 (⟨true, true, true, true⟩))
  | .byCA_6409 => interpretationOf library specificTradeFromCA_6043Code specificTradeFromCA_6043Plan
      .specificTradeFromCA_6043 .specificTradeFromCA_6043 specificTradeFromCA_6043_every_paragraph (.byCA_6409 (⟨true, true, true, true⟩))
  | .byCA_32457 => interpretationOf library specificTradeFromCA_6043Code specificTradeFromCA_6043Plan
      .specificTradeFromCA_6043 .specificTradeFromCA_6043 specificTradeFromCA_6043_every_paragraph (.byCA_32457 (⟨.incomingVendorBeer, ⟨2025, 5, 15⟩, true, true, true, true, true⟩))
  | .byCA_19731 => interpretationOf library specificTradeFromCA_6043Code specificTradeFromCA_6043Plan
      .specificTradeFromCA_6043 .specificTradeFromCA_6043 specificTradeFromCA_6043_every_paragraph (.byCA_19731 (⟨⟨2025, 5, 15⟩, none, ⟨2025, 5, 15⟩, true, true, false, false, ⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, true, true, true, true, 125, 125⟩))
  | .byCA_19734 => interpretationOf library specificTradeFromCA_6043Code specificTradeFromCA_6043Plan
      .specificTradeFromCA_6043 .specificTradeFromCA_6043 specificTradeFromCA_6043_every_paragraph (.byCA_19734 ((125, 125)))
  | .byCA_19738 => interpretationOf library specificTradeFromCA_6043Code specificTradeFromCA_6043Plan
      .specificTradeFromCA_6043 .specificTradeFromCA_6043 specificTradeFromCA_6043_every_paragraph (.byCA_19738 (⟨true, true, true, true, true, true, 125, true⟩))
  | .byCA_7053 => interpretationOf library specificTradeFromCA_6043Code specificTradeFromCA_6043Plan
      .specificTradeFromCA_6043 .specificTradeFromCA_6043 specificTradeFromCA_6043_every_paragraph (.byCA_7053 (⟨true, true, true, true, true, true, none⟩))
  | .byCA_7054 => interpretationOf library specificTradeFromCA_6043Code specificTradeFromCA_6043Plan
      .specificTradeFromCA_6043 .specificTradeFromCA_6043 specificTradeFromCA_6043_every_paragraph (.byCA_7054 (⟨true, true, true, true, true, true, none⟩))
  | .byCA_7055 => interpretationOf library specificTradeFromCA_6043Code specificTradeFromCA_6043Plan
      .specificTradeFromCA_6043 .specificTradeFromCA_6043 specificTradeFromCA_6043_every_paragraph (.byCA_7055 (⟨true, true, true, true, true, true, none⟩))
  | .byCA_7071 => interpretationOf library specificTradeFromCA_6043Code specificTradeFromCA_6043Plan
      .specificTradeFromCA_6043 .specificTradeFromCA_6043 specificTradeFromCA_6043_every_paragraph (.byCA_7071 (⟨⟨2025, 5, 15⟩, none, ⟨2025, 5, 15⟩, true, true, false, false, ⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, true, true, true, true, 125, 125⟩))
  | .byCA_7075 => interpretationOf library specificTradeFromCA_6043Code specificTradeFromCA_6043Plan
      .specificTradeFromCA_6043 .specificTradeFromCA_6043 specificTradeFromCA_6043_every_paragraph (.byCA_7075 (⟨true, true, true, true, true, true, 125, true⟩))
  | .byCA_7076 => interpretationOf library specificTradeFromCA_6043Code specificTradeFromCA_6043Plan
      .specificTradeFromCA_6043 .specificTradeFromCA_6043 specificTradeFromCA_6043_every_paragraph (.byCA_7076 (true))
  | .byCA_7089 => interpretationOf library specificTradeFromCA_6043Code specificTradeFromCA_6043Plan
      .specificTradeFromCA_6043 .specificTradeFromCA_6043 specificTradeFromCA_6043_every_paragraph (.byCA_7089 ((125, 125)))
  | .byCA_7098 => interpretationOf library specificTradeFromCA_6043Code specificTradeFromCA_6043Plan
      .specificTradeFromCA_6043 .specificTradeFromCA_6043 specificTradeFromCA_6043_every_paragraph (.byCA_7098 (none))
  | .byCA_7101_3 => interpretationOf library specificTradeFromCA_6043Code specificTradeFromCA_6043Plan
      .specificTradeFromCA_6043 .specificTradeFromCA_6043 specificTradeFromCA_6043_every_paragraph (.byCA_7101_3 ((125, 125)))
  | .byCA_7101 => interpretationOf library specificTradeFromCA_6043Code specificTradeFromCA_6043Plan
      .specificTradeFromCA_6043 .specificTradeFromCA_6043 specificTradeFromCA_6043_every_paragraph (.byCA_7101 ((125, true)))
  | .byCA_7104_1 => interpretationOf library specificTradeFromCA_6043Code specificTradeFromCA_6043Plan
      .specificTradeFromCA_6043 .specificTradeFromCA_6043 specificTradeFromCA_6043_every_paragraph (.byCA_7104_1 ((true, true)))
  | .byCA_7153 => interpretationOf library specificTradeFromCA_6043Code specificTradeFromCA_6043Plan
      .specificTradeFromCA_6043 .specificTradeFromCA_6043 specificTradeFromCA_6043_every_paragraph (.byCA_7153 ((true, false)))
  | .byCA_7154 => interpretationOf library specificTradeFromCA_6043Code specificTradeFromCA_6043Plan
      .specificTradeFromCA_6043 .specificTradeFromCA_6043 specificTradeFromCA_6043_every_paragraph (.byCA_7154 ((⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩)))
  | .byCA_7176 => interpretationOf library specificTradeFromCA_6043Code specificTradeFromCA_6043Plan
      .specificTradeFromCA_6043 .specificTradeFromCA_6043 specificTradeFromCA_6043_every_paragraph (.byCA_7176 ((⟨2025, 5, 15⟩, (⟨2025, 5, 15⟩, true))))
  | .byCA_11337 => interpretationOf library specificTransportCode specificTransportPlan
      .specificTransport .specificTransport specificTransport_every_paragraph (.byCA_11337 (⟨2025, true, none, true⟩))
  | .byCA_11651_5 => interpretationOf library specificTransportCode specificTransportPlan
      .specificTransport .specificTransport specificTransport_every_paragraph (.byCA_11651_5 (⟨2025, true, none, true⟩))
  | .byCA_40045 => interpretationOf library specificTransportCode specificTransportPlan
      .specificTransport .specificTransport specificTransport_every_paragraph (.byCA_40045 (⟨⟨2025, 5, 15⟩, true, true, (.some true), true, true, 125, (.some 125), 125, 125, 125, .exempt, true, true⟩))
  | .byCA_40046 => interpretationOf library specificTransportCode specificTransportPlan
      .specificTransport .specificTransport specificTransport_every_paragraph (.byCA_40046 (⟨⟨2025, 5, 15⟩, true, true, none, true, true, 125, none, 125, 125, 125, .taxable, true, true⟩))
  | .byCA_1017 => interpretationOf library specificValuationCode specificValuationPlan
      .specificValuation .specificValuation specificValuation_every_paragraph (.byCA_1017 (⟨true, true, true, 3, true, 125, true⟩))
  | .byCA_1018 => interpretationOf library specificValuationCode specificValuationPlan
      .specificValuation .specificValuation specificValuation_every_paragraph (.byCA_1018 (⟨true, true, true, 3, true, 125, true⟩))
  | .byCA_1019 => interpretationOf library specificValuationCode specificValuationPlan
      .specificValuation .specificValuation specificValuation_every_paragraph (.byCA_1019 (⟨true, true, true, 3, true, 125, true⟩))
  | .byCA_1020 => interpretationOf library specificValuationCode specificValuationPlan
      .specificValuation .specificValuation specificValuation_every_paragraph (.byCA_1020 (⟨true, true, true, 3, true, 125, true⟩))
  | .byCA_1137 => interpretationOf library specificValuationCode specificValuationPlan
      .specificValuation .specificValuation specificValuation_every_paragraph (.byCA_1137 (⟨⟨(.cons 7 (.cons 12 [])), true, (.some 12), false, true, true, true, (.some 7)⟩, ⟨false, false, false, 7, false, 7, false⟩, 7⟩))
  | .byCA_1139 => interpretationOf library specificValuationCode specificValuationPlan
      .specificValuation .specificValuation specificValuation_every_paragraph (.byCA_1139 (⟨(.cons 125 []), false, (.some 3), true, true, true, true, (.some 3)⟩))
  | .byCA_1140 => interpretationOf library specificValuationCode specificValuationPlan
      .specificValuation .specificValuation specificValuation_every_paragraph (.byCA_1140 (⟨(.cons 125 []), false, (.some 3), true, true, true, true, (.some 3)⟩))
  | .byCA_1141 => interpretationOf library specificValuationCode specificValuationPlan
      .specificValuation .specificValuation specificValuation_every_paragraph (.byCA_1141 (⟨(.cons 125 []), false, (.some 3), true, true, true, true, (.some 3)⟩))
  | .byCA_402_5 => interpretationOf library specificValuationCode specificValuationPlan
      .specificValuation .specificValuation specificValuation_every_paragraph (.byCA_402_5 (⟨92, true, true, true, true, true, true, true, true⟩))
  | .byCA_402_95 => interpretationOf library specificValuationCode specificValuationPlan
      .specificValuation .specificValuation specificValuation_every_paragraph (.byCA_402_95 (⟨true, true, 125, 125, 125, true, ⟨92, true, true, true, true, true, true, true, true⟩⟩))
  | .byCA_402_9 => interpretationOf library specificValuationCode specificValuationPlan
      .specificValuation .specificValuation specificValuation_every_paragraph (.byCA_402_9 (⟨true, true, 125, 125, 125, true, ⟨92, true, true, true, true, true, true, true, true⟩⟩))
  | .byCA_103 => interpretationOf library specificValuationCode specificValuationPlan
      .specificValuation .specificValuation specificValuation_every_paragraph (.byCA_103 (⟨true, .landRight, true⟩))
  | .byCA_107_10 => interpretationOf library specificValuationCode specificValuationPlan
      .specificValuation .specificValuation specificValuation_every_paragraph (.byCA_107_10 ((true, (true, true))))
  | .byCA_109 => interpretationOf library specificValuationCode specificValuationPlan
      .specificValuation .specificValuation specificValuation_every_paragraph (.byCA_109 ((true, true)))
  | .byCA_110_5 => interpretationOf library specificValuationCode specificValuationPlan
      .specificValuation .specificValuation specificValuation_every_paragraph (.byCA_110_5 ((125, none)))
  | .byCA_115 => interpretationOf library specificValuationCode specificValuationPlan
      .specificValuation .specificValuation specificValuation_every_paragraph (.byCA_115 ((true, true)))
  | .byCA_117 => interpretationOf library specificValuationCode specificValuationPlan
      .specificValuation .specificValuation specificValuation_every_paragraph (.byCA_117 (⟨2025, 5, 15⟩))
  | .byCA_118 => interpretationOf library specificValuationCode specificValuationPlan
      .specificValuation .specificValuation specificValuation_every_paragraph (.byCA_118 ((⟨2025, 5, 15⟩, (⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩))))
  | .byCA_121 => interpretationOf library specificValuationCode specificValuationPlan
      .specificValuation .specificValuation specificValuation_every_paragraph (.byCA_121 ((true, (true, true))))
  | .byCA_124 => interpretationOf library specificValuationCode specificValuationPlan
      .specificValuation .specificValuation specificValuation_every_paragraph (.byCA_124 ((true, true)))
  | .byCA_155_3 => interpretationOf library specificValuationCode specificValuationPlan
      .specificValuation .specificValuation specificValuation_every_paragraph (.byCA_155_3 (⟨true, true, true, true, true, 40⟩))
  | .byCA_155 => interpretationOf library specificValuationCode specificValuationPlan
      .specificValuation .specificValuation specificValuation_every_paragraph (.byCA_155 (⟨true, true, true, true, true, 40⟩))
  | .byCA_156 => interpretationOf library specificValuationCode specificValuationPlan
      .specificValuation .specificValuation specificValuation_every_paragraph (.byCA_156 (⟨true, true, true, true⟩))
  | .byCA_160 => interpretationOf library specificValuationCode specificValuationPlan
      .specificValuation .specificValuation specificValuation_every_paragraph (.byCA_160 ((true, "sample")))
  | .byCA_162_5 => interpretationOf library specificValuationCode specificValuationPlan
      .specificValuation .specificValuation specificValuation_every_paragraph (.byCA_162_5 ((true, (true, true))))
  | .byCA_168_5 => interpretationOf library specificValuationFromCA_168_5Code specificValuationFromCA_168_5Plan
      .specificValuationFromCA_168_5 .specificValuationFromCA_168_5 specificValuationFromCA_168_5_every_paragraph (.byCA_168_5 ((true, true)))
  | .byCA_172 => interpretationOf library specificValuationFromCA_168_5Code specificValuationFromCA_168_5Plan
      .specificValuationFromCA_168_5 .specificValuationFromCA_168_5 specificValuationFromCA_168_5_every_paragraph (.byCA_172 (⟨2025, true, 125, 125, true⟩))
  | .byCA_194_2 => interpretationOf library specificValuationFromCA_168_5Code specificValuationFromCA_168_5Plan
      .specificValuationFromCA_168_5 .specificValuationFromCA_168_5 specificValuationFromCA_168_5_every_paragraph (.byCA_194_2 ((⟨2025, 5, 15⟩, 125)))
  | .byCA_194_3 => interpretationOf library specificValuationFromCA_168_5Code specificValuationFromCA_168_5Plan
      .specificValuationFromCA_168_5 .specificValuationFromCA_168_5 specificValuationFromCA_168_5_every_paragraph (.byCA_194_3 ((⟨2025, 5, 15⟩, 125)))
  | .byCA_194_4 => interpretationOf library specificValuationFromCA_168_5Code specificValuationFromCA_168_5Plan
      .specificValuationFromCA_168_5 .specificValuationFromCA_168_5 specificValuationFromCA_168_5_every_paragraph (.byCA_194_4 ((⟨2025, 5, 15⟩, 125)))
  | .byCA_194_5 => interpretationOf library specificValuationFromCA_168_5Code specificValuationFromCA_168_5Plan
      .specificValuationFromCA_168_5 .specificValuationFromCA_168_5 specificValuationFromCA_168_5_every_paragraph (.byCA_194_5 ((⟨2025, 5, 15⟩, 125)))
  | .byCA_195_1 => interpretationOf library specificValuationFromCA_168_5Code specificValuationFromCA_168_5Plan
      .specificValuationFromCA_168_5 .specificValuationFromCA_168_5 specificValuationFromCA_168_5_every_paragraph (.byCA_195_1 ((true, (⟨2025, 5, 15⟩, true))))
  | .byCA_223 => interpretationOf library specificValuationFromCA_168_5Code specificValuationFromCA_168_5Plan
      .specificValuationFromCA_168_5 .specificValuationFromCA_168_5 specificValuationFromCA_168_5_every_paragraph (.byCA_223 ((true, (true, false))))
  | .byCA_401_3 => interpretationOf library specificValuationFromCA_168_5Code specificValuationFromCA_168_5Plan
      .specificValuationFromCA_168_5 .specificValuationFromCA_168_5 specificValuationFromCA_168_5_every_paragraph (.byCA_401_3 (⟨2025, 5, 15⟩))
  | .byCA_401 => interpretationOf library specificValuationFromCA_168_5Code specificValuationFromCA_168_5Plan
      .specificValuationFromCA_168_5 .specificValuationFromCA_168_5 specificValuationFromCA_168_5_every_paragraph (.byCA_401 ((true, 125)))
  | .byCA_81 => interpretationOf library specificValuationFromCA_168_5Code specificValuationFromCA_168_5Plan
      .specificValuationFromCA_168_5 .specificValuationFromCA_168_5 specificValuationFromCA_168_5_every_paragraph (.byCA_81 (⟨(.completed 2024), 2024, true, false⟩))
  | .byCA_82 => interpretationOf library specificValuationFromCA_168_5Code specificValuationFromCA_168_5Plan
      .specificValuationFromCA_168_5 .specificValuationFromCA_168_5 specificValuationFromCA_168_5_every_paragraph (.byCA_82 (⟨(.inProgress 2025), 2025, true, true⟩))
  | .byCA_423_4 => interpretationOf library specificValuationFromCA_168_5Code specificValuationFromCA_168_5Plan
      .specificValuationFromCA_168_5 .specificValuationFromCA_168_5 specificValuationFromCA_168_5_every_paragraph (.byCA_423_4 (⟨(.openLand 500), true, none, 125, 125, 125, 500, true, 125, 125, true⟩))
  | .byCA_5331 => interpretationOf library specificValuationFromCA_168_5Code specificValuationFromCA_168_5Plan
      .specificValuationFromCA_168_5 .specificValuationFromCA_168_5 specificValuationFromCA_168_5_every_paragraph (.byCA_5331 (.privateParty))
  | .byCA_5332 => interpretationOf library specificValuationFromCA_168_5Code specificValuationFromCA_168_5Plan
      .specificValuationFromCA_168_5 .specificValuationFromCA_168_5 specificValuationFromCA_168_5_every_paragraph (.byCA_5332 (.privateParty))
  | .byCA_5362 => interpretationOf library specificValuationFromCA_168_5Code specificValuationFromCA_168_5Plan
      .specificValuationFromCA_168_5 .specificValuationFromCA_168_5 specificValuationFromCA_168_5_every_paragraph (.byCA_5362 (⟨true, .airTaxi, (.some "sample"), .publicCA, false, true, true, 125, 125, true, true, true, true, (.some true)⟩))
  | .byCA_5703 => interpretationOf library specificValuationFromCA_168_5Code specificValuationFromCA_168_5Plan
      .specificValuationFromCA_168_5 .specificValuationFromCA_168_5 specificValuationFromCA_168_5_every_paragraph (.byCA_5703 (⟨true, 30, true, true, true, true, 125, true, false, none, (.here "sample")⟩))
  | .byCA_5705 => interpretationOf library specificValuationFromCA_168_5Code specificValuationFromCA_168_5Plan
      .specificValuationFromCA_168_5 .specificValuationFromCA_168_5 specificValuationFromCA_168_5_every_paragraph (.byCA_5705 (⟨true, 30, true, true, true, true, 125, true, false, none, (.here "sample")⟩))
  | .byCA_5717 => interpretationOf library specificValuationFromCA_168_5Code specificValuationFromCA_168_5Plan
      .specificValuationFromCA_168_5 .specificValuationFromCA_168_5 specificValuationFromCA_168_5_every_paragraph (.byCA_5717 (⟨true, 30, true, true, true, true, 125, true, false, none, (.here "sample")⟩))
  | .byCA_5718 => interpretationOf library specificValuationFromCA_168_5Code specificValuationFromCA_168_5Plan
      .specificValuationFromCA_168_5 .specificValuationFromCA_168_5 specificValuationFromCA_168_5_every_paragraph (.byCA_5718 (⟨true, 30, true, true, true, true, 125, true, false, none, (.here "sample")⟩))
  | .byCA_5741 => interpretationOf library specificValuationFromCA_168_5Code specificValuationFromCA_168_5Plan
      .specificValuationFromCA_168_5 .specificValuationFromCA_168_5 specificValuationFromCA_168_5_every_paragraph (.byCA_5741 (⟨true, 30, true, true, true, true, 125, true, false, none, (.here "sample")⟩))

def catalog : List Code := [
  .byCA_6043, .byCA_6046, .byCA_6391, .byCA_6403, .byCA_6407,
  .byCA_6408, .byCA_6409, .byCA_32457, .byCA_19731, .byCA_19734,
  .byCA_19738, .byCA_7053, .byCA_7054, .byCA_7055, .byCA_7071,
  .byCA_7075, .byCA_7076, .byCA_7089, .byCA_7098, .byCA_7101_3,
  .byCA_7101, .byCA_7104_1, .byCA_7153, .byCA_7154, .byCA_7176,
  .byCA_11337, .byCA_11651_5, .byCA_40045, .byCA_40046, .byCA_1017,
  .byCA_1018, .byCA_1019, .byCA_1020, .byCA_1137, .byCA_1139,
  .byCA_1140, .byCA_1141, .byCA_402_5, .byCA_402_95, .byCA_402_9,
  .byCA_103, .byCA_107_10, .byCA_109, .byCA_110_5, .byCA_115,
  .byCA_117, .byCA_118, .byCA_121, .byCA_124, .byCA_155_3,
  .byCA_155, .byCA_156, .byCA_160, .byCA_162_5, .byCA_168_5,
  .byCA_172, .byCA_194_2, .byCA_194_3, .byCA_194_4, .byCA_194_5,
  .byCA_195_1, .byCA_223, .byCA_401_3, .byCA_401, .byCA_81,
  .byCA_82, .byCA_423_4, .byCA_5331, .byCA_5332, .byCA_5362,
  .byCA_5703, .byCA_5705, .byCA_5717, .byCA_5718, .byCA_5741]
end TaxLaw.SingleDecisionsSpecificTradeFromCA_6043Law
