import TaxLaw.SingleDecisionsSpecificIncomeFromCA_23736_3Rules
namespace TaxLaw.SingleDecisionsSpecificIncomeFromCA_23736_3Law
open Lean
open TaxLaw.SingleDecisionsLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def specificIncomeFromCA_23736_3Code : SpecificIncomeFromCA_23736_3Test → Code
  | .byCA_23736_3 .. => .byCA_23736_3
  | .byCA_23736_4 .. => .byCA_23736_4
  | .byCA_23741 .. => .byCA_23741
  | .byCA_19512 .. => .byCA_19512
  | .byCA_19516 .. => .byCA_19516
  | .byCA_19778 .. => .byCA_19778
  | .byCA_182 .. => .byCA_182
  | .byCA_183 .. => .byCA_183
  | .byCA_195_102 .. => .byCA_195_102
  | .byCA_195_105 .. => .byCA_195_105
  | .byCA_195_108 .. => .byCA_195_108
  | .byCA_195_111 .. => .byCA_195_111
  | .byCA_195_117 .. => .byCA_195_117
  | .byCA_195_121 .. => .byCA_195_121
  | .byCA_195_124 .. => .byCA_195_124
  | .byCA_195_129 .. => .byCA_195_129
  | .byCA_195_132 .. => .byCA_195_132
  | .byCA_195_135 .. => .byCA_195_135
  | .byCA_195_138 .. => .byCA_195_138
  | .byCA_195_141 .. => .byCA_195_141
  | .byCA_195_144 .. => .byCA_195_144
  | .byCA_195_165 .. => .byCA_195_165
  | .byCA_195_168 .. => .byCA_195_168
  | .byCA_195_171 .. => .byCA_195_171
  | .byCA_195_177 .. => .byCA_195_177

theorem specificIncomeFromCA_23736_3_every_paragraph (x : SpecificIncomeFromCA_23736_3Test) :
    coveredRows (specificIncomeFromCA_23736_3Plan x) (specificIncomeFromCA_23736_3Code x).words ∧
    consequence ⟨specificIncomeFromCA_23736_3Code x,some true,.specificIncomeFromCA_23736_3 x⟩ = .effect (.specificIncomeFromCA_23736_3 (decidePlan (specificIncomeFromCA_23736_3Plan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def specificIncomeFromCA_195_2Code : SpecificIncomeFromCA_195_2Test → Code
  | .byCA_195_2 .. => .byCA_195_2
  | .byCA_195_3 .. => .byCA_195_3
  | .byCA_195_4 .. => .byCA_195_4
  | .byCA_195_5 .. => .byCA_195_5
  | .byCA_195_6 .. => .byCA_195_6
  | .byCA_195_71 .. => .byCA_195_71
  | .byCA_195_72 .. => .byCA_195_72
  | .byCA_195_73 .. => .byCA_195_73
  | .byCA_195_77 .. => .byCA_195_77
  | .byCA_195_78 .. => .byCA_195_78
  | .byCA_195_79 .. => .byCA_195_79
  | .byCA_195_7 .. => .byCA_195_7
  | .byCA_195_80 .. => .byCA_195_80
  | .byCA_195_81 .. => .byCA_195_81
  | .byCA_195_82 .. => .byCA_195_82
  | .byCA_195_83 .. => .byCA_195_83
  | .byCA_195_84 .. => .byCA_195_84
  | .byCA_195_85 .. => .byCA_195_85
  | .byCA_195_86 .. => .byCA_195_86
  | .byCA_195_87 .. => .byCA_195_87
  | .byCA_195_88 .. => .byCA_195_88
  | .byCA_195_89 .. => .byCA_195_89
  | .byCA_195_90 .. => .byCA_195_90
  | .byCA_195_91 .. => .byCA_195_91
  | .byCA_195_93 .. => .byCA_195_93

theorem specificIncomeFromCA_195_2_every_paragraph (x : SpecificIncomeFromCA_195_2Test) :
    coveredRows (specificIncomeFromCA_195_2Plan x) (specificIncomeFromCA_195_2Code x).words ∧
    consequence ⟨specificIncomeFromCA_195_2Code x,some true,.specificIncomeFromCA_195_2 x⟩ = .effect (.specificIncomeFromCA_195_2 (decidePlan (specificIncomeFromCA_195_2Plan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def specificIncomeFromCA_195_96Code : SpecificIncomeFromCA_195_96Test → Code
  | .byCA_195_96 .. => .byCA_195_96
  | .byCA_195_99 .. => .byCA_195_99
  | .byCA_196_1 .. => .byCA_196_1
  | .byCA_196_2 .. => .byCA_196_2
  | .byCA_196_3 .. => .byCA_196_3
  | .byCA_196_5 .. => .byCA_196_5
  | .byCA_196_61 .. => .byCA_196_61
  | .byCA_196_62 .. => .byCA_196_62
  | .byCA_196_63 .. => .byCA_196_63
  | .byCA_196_65 .. => .byCA_196_65
  | .byCA_196_66 .. => .byCA_196_66
  | .byCA_196_67 .. => .byCA_196_67
  | .byCA_196_7 .. => .byCA_196_7
  | .byCA_196_8 .. => .byCA_196_8
  | .byCA_196_91 .. => .byCA_196_91
  | .byCA_196_92 .. => .byCA_196_92
  | .byCA_196_94 .. => .byCA_196_94
  | .byCA_196_95 .. => .byCA_196_95
  | .byCA_196_96 .. => .byCA_196_96
  | .byCA_196_97 .. => .byCA_196_97
  | .byCA_196_98 .. => .byCA_196_98
  | .byCA_196_99 .. => .byCA_196_99
  | .byCA_196_9 .. => .byCA_196_9
  | .byCA_198_1 .. => .byCA_198_1

theorem specificIncomeFromCA_195_96_every_paragraph (x : SpecificIncomeFromCA_195_96Test) :
    coveredRows (specificIncomeFromCA_195_96Plan x) (specificIncomeFromCA_195_96Code x).words ∧
    consequence ⟨specificIncomeFromCA_195_96Code x,some true,.specificIncomeFromCA_195_96 x⟩ = .effect (.specificIncomeFromCA_195_96 (decidePlan (specificIncomeFromCA_195_96Plan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def specificInsuranceCode : SpecificInsuranceTest → Code
  | .byCA_100_2 .. => .byCA_100_2
  | .byCA_100_4 .. => .byCA_100_4
  | .byCA_95_4 .. => .byCA_95_4
  | .byCA_96_19 .. => .byCA_96_19
  | .byCA_96_24 .. => .byCA_96_24
  | .byCA_96_25 .. => .byCA_96_25
  | .byCA_96_27 .. => .byCA_96_27
  | .byCA_96_52 .. => .byCA_96_52
  | .byCA_96_7 .. => .byCA_96_7
  | .byCA_96_81 .. => .byCA_96_81
  | .byCA_97_22 .. => .byCA_97_22
  | .byCA_97_32 .. => .byCA_97_32
  | .byCA_97_35 .. => .byCA_97_35
  | .byCA_97_401 .. => .byCA_97_401
  | .byCA_97_75 .. => .byCA_97_75
  | .byCA_97_77 .. => .byCA_97_77
  | .byCA_98_03 .. => .byCA_98_03
  | .byUS_9834 .. => .byUS_9834
  | .byCA_12001 .. => .byCA_12001
  | .byCA_12071 .. => .byCA_12071
  | .byCA_12072 .. => .byCA_12072
  | .byCA_12075 .. => .byCA_12075
  | .byCA_12076 .. => .byCA_12076
  | .byCA_12077 .. => .byCA_12077
  | .byCA_12078 .. => .byCA_12078

theorem specificInsurance_every_paragraph (x : SpecificInsuranceTest) :
    coveredRows (specificInsurancePlan x) (specificInsuranceCode x).words ∧
    consequence ⟨specificInsuranceCode x,some true,.specificInsurance x⟩ = .effect (.specificInsurance (decidePlan (specificInsurancePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def specificInsuranceFromCA_12101Code : SpecificInsuranceFromCA_12101Test → Code
  | .byCA_12101 .. => .byCA_12101
  | .byCA_12102 .. => .byCA_12102
  | .byCA_12105 .. => .byCA_12105
  | .byCA_12106 .. => .byCA_12106
  | .byCA_12221 .. => .byCA_12221
  | .byCA_12222 .. => .byCA_12222
  | .byCA_12232 .. => .byCA_12232
  | .byCA_12240 .. => .byCA_12240
  | .byCA_12241 .. => .byCA_12241
  | .byCA_12259 .. => .byCA_12259
  | .byCA_12411 .. => .byCA_12411
  | .byCA_12424 .. => .byCA_12424
  | .byCA_12435 .. => .byCA_12435
  | .byCA_12682 .. => .byCA_12682
  | .byCA_12802 .. => .byCA_12802
  | .byCA_12803 .. => .byCA_12803
  | .byCA_12978 .. => .byCA_12978
  | .byCA_13103 .. => .byCA_13103
  | .byCA_13104 .. => .byCA_13104
  | .byCA_13151 .. => .byCA_13151

theorem specificInsuranceFromCA_12101_every_paragraph (x : SpecificInsuranceFromCA_12101Test) :
    coveredRows (specificInsuranceFromCA_12101Plan x) (specificInsuranceFromCA_12101Code x).words ∧
    consequence ⟨specificInsuranceFromCA_12101Code x,some true,.specificInsuranceFromCA_12101 x⟩ = .effect (.specificInsuranceFromCA_12101 (decidePlan (specificInsuranceFromCA_12101Plan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .byCA_23736_3 => interpretationOf library specificIncomeFromCA_23736_3Code specificIncomeFromCA_23736_3Plan
      .specificIncomeFromCA_23736_3 .specificIncomeFromCA_23736_3 specificIncomeFromCA_23736_3_every_paragraph (.byCA_23736_3 (⟨true, .none, 20251231, ⟨(.qualified401 true), .unrelated, (.lend true true none none), 2025, true, ⟨none, none, true⟩, ⟨none, none, true⟩, false⟩⟩))
  | .byCA_23736_4 => interpretationOf library specificIncomeFromCA_23736_3Code specificIncomeFromCA_23736_3Plan
      .specificIncomeFromCA_23736_3 .specificIncomeFromCA_23736_3 specificIncomeFromCA_23736_3_every_paragraph (.byCA_23736_4 (⟨true, .none, 20251231, ⟨(.qualified401 true), .unrelated, (.lend true true none none), 2025, true, ⟨none, none, true⟩, ⟨none, none, true⟩, false⟩⟩))
  | .byCA_23741 => interpretationOf library specificIncomeFromCA_23736_3Code specificIncomeFromCA_23736_3Plan
      .specificIncomeFromCA_23736_3 .specificIncomeFromCA_23736_3 specificIncomeFromCA_23736_3_every_paragraph (.byCA_23741 (⟨125, 125, true, true⟩))
  | .byCA_19512 => interpretationOf library specificIncomeFromCA_23736_3Code specificIncomeFromCA_23736_3Plan
      .specificIncomeFromCA_23736_3 .specificIncomeFromCA_23736_3 specificIncomeFromCA_23736_3_every_paragraph (.byCA_19512 (⟨true, true, 82000, 125, 125, 125, (.cons ⟨.tax, 125⟩ []), ⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, false, false, false⟩))
  | .byCA_19516 => interpretationOf library specificIncomeFromCA_23736_3Code specificIncomeFromCA_23736_3Plan
      .specificIncomeFromCA_23736_3 .specificIncomeFromCA_23736_3 specificIncomeFromCA_23736_3_every_paragraph (.byCA_19516 (⟨true, true, 82000, 125, 125, 125, (.cons ⟨.tax, 125⟩ []), ⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, false, false, false⟩))
  | .byCA_19778 => interpretationOf library specificIncomeFromCA_23736_3Code specificIncomeFromCA_23736_3Plan
      .specificIncomeFromCA_23736_3 .specificIncomeFromCA_23736_3 specificIncomeFromCA_23736_3_every_paragraph (.byCA_19778 (⟨⟨true, true, true, true, false, true⟩, 2025, true, none, none, none, none, 125, 125, 125, 125, 500, true⟩))
  | .byCA_182 => interpretationOf library specificIncomeFromCA_23736_3Code specificIncomeFromCA_23736_3Plan
      .specificIncomeFromCA_23736_3 .specificIncomeFromCA_23736_3 specificIncomeFromCA_23736_3_every_paragraph (.byCA_182 (⟨true, 125, 125, 125, 500, 500, 500, true⟩))
  | .byCA_183 => interpretationOf library specificIncomeFromCA_23736_3Code specificIncomeFromCA_23736_3Plan
      .specificIncomeFromCA_23736_3 .specificIncomeFromCA_23736_3 specificIncomeFromCA_23736_3_every_paragraph (.byCA_183 (⟨true, 125, 125, 125, 500, 500, 500, true⟩))
  | .byCA_195_102 => interpretationOf library specificIncomeFromCA_23736_3Code specificIncomeFromCA_23736_3Plan
      .specificIncomeFromCA_23736_3 .specificIncomeFromCA_23736_3 specificIncomeFromCA_23736_3_every_paragraph (.byCA_195_102 (⟨⟨"flooding-rain", ⟨2005, 12, 19⟩, "Del Norte", 2005, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨2005, 12, 20⟩), (.some ⟨2005, 12, 20⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_195_105 => interpretationOf library specificIncomeFromCA_23736_3Code specificIncomeFromCA_23736_3Plan
      .specificIncomeFromCA_23736_3 .specificIncomeFromCA_23736_3 specificIncomeFromCA_23736_3_every_paragraph (.byCA_195_105 (⟨⟨"flooding-rain", ⟨2005, 12, 19⟩, "Alameda", 2005, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨2005, 12, 20⟩), (.some ⟨2005, 12, 20⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_195_108 => interpretationOf library specificIncomeFromCA_23736_3Code specificIncomeFromCA_23736_3Plan
      .specificIncomeFromCA_23736_3 .specificIncomeFromCA_23736_3 specificIncomeFromCA_23736_3_every_paragraph (.byCA_195_108 (⟨⟨"proclamation", ⟨2006, 1, 1⟩, "Ventura", 2006, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨2006, 12, 5⟩), (.some ⟨2006, 12, 5⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_195_111 => interpretationOf library specificIncomeFromCA_23736_3Code specificIncomeFromCA_23736_3Plan
      .specificIncomeFromCA_23736_3 .specificIncomeFromCA_23736_3 specificIncomeFromCA_23736_3_every_paragraph (.byCA_195_111 (⟨⟨"wildfire-start", ⟨2006, 10, 26⟩, "Riverside", 2006, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨2006, 12, 5⟩), (.some ⟨2006, 12, 5⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_195_117 => interpretationOf library specificIncomeFromCA_23736_3Code specificIncomeFromCA_23736_3Plan
      .specificIncomeFromCA_23736_3 .specificIncomeFromCA_23736_3 specificIncomeFromCA_23736_3_every_paragraph (.byCA_195_117 (⟨⟨"freeze-start", ⟨2007, 1, 11⟩, "El Dorado", 2006, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨2007, 1, 12⟩), (.some ⟨2007, 1, 12⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_195_121 => interpretationOf library specificIncomeFromCA_23736_3Code specificIncomeFromCA_23736_3Plan
      .specificIncomeFromCA_23736_3 .specificIncomeFromCA_23736_3 specificIncomeFromCA_23736_3_every_paragraph (.byCA_195_121 (⟨⟨"wildfire-start", ⟨2007, 6, 24⟩, "El Dorado", 2007, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨2007, 12, 5⟩), (.some ⟨2007, 12, 5⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_195_124 => interpretationOf library specificIncomeFromCA_23736_3Code specificIncomeFromCA_23736_3Plan
      .specificIncomeFromCA_23736_3 .specificIncomeFromCA_23736_3 specificIncomeFromCA_23736_3_every_paragraph (.byCA_195_124 (⟨⟨"Zaca-start", ⟨2007, 7, 4⟩, "Santa Barbara", 2007, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨2007, 12, 5⟩), (.some ⟨2007, 12, 5⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_195_129 => interpretationOf library specificIncomeFromCA_23736_3Code specificIncomeFromCA_23736_3Plan
      .specificIncomeFromCA_23736_3 .specificIncomeFromCA_23736_3 specificIncomeFromCA_23736_3_every_paragraph (.byCA_195_129 (⟨⟨"disaster-proclamation", ⟨2007, 9, 15⟩, "Los Angeles", 2008, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨2008, 12, 5⟩), (.some ⟨2008, 12, 5⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_195_132 => interpretationOf library specificIncomeFromCA_23736_3Code specificIncomeFromCA_23736_3Plan
      .specificIncomeFromCA_23736_3 .specificIncomeFromCA_23736_3 specificIncomeFromCA_23736_3_every_paragraph (.byCA_195_132 (⟨⟨"wind-start", ⟨2007, 10, 20⟩, "Riverside", 2008, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨2008, 12, 5⟩), (.some ⟨2008, 12, 5⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_195_135 => interpretationOf library specificIncomeFromCA_23736_3Code specificIncomeFromCA_23736_3Plan
      .specificIncomeFromCA_23736_3 .specificIncomeFromCA_23736_3 specificIncomeFromCA_23736_3_every_paragraph (.byCA_195_135 (⟨⟨"wildfire", ⟨2008, 5, 1⟩, "Butte", 2008, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨2008, 12, 5⟩), (.some ⟨2008, 12, 5⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_195_138 => interpretationOf library specificIncomeFromCA_23736_3Code specificIncomeFromCA_23736_3Plan
      .specificIncomeFromCA_23736_3 .specificIncomeFromCA_23736_3 specificIncomeFromCA_23736_3_every_paragraph (.byCA_195_138 (⟨⟨"wildfire-start", ⟨2008, 7, 1⟩, "Santa Barbara", 2008, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨2008, 12, 5⟩), (.some ⟨2008, 12, 5⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_195_141 => interpretationOf library specificIncomeFromCA_23736_3Code specificIncomeFromCA_23736_3Plan
      .specificIncomeFromCA_23736_3 .specificIncomeFromCA_23736_3 specificIncomeFromCA_23736_3_every_paragraph (.byCA_195_141 (⟨⟨"wildfire-start", ⟨2007, 7, 6⟩, "Inyo", 2008, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨2008, 12, 5⟩), (.some ⟨2008, 12, 5⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_195_144 => interpretationOf library specificIncomeFromCA_23736_3Code specificIncomeFromCA_23736_3Plan
      .specificIncomeFromCA_23736_3 .specificIncomeFromCA_23736_3 specificIncomeFromCA_23736_3_every_paragraph (.byCA_195_144 (⟨⟨"wildfire-start", ⟨2008, 5, 22⟩, "Humboldt", 2008, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨2008, 12, 5⟩), (.some ⟨2008, 12, 5⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_195_165 => interpretationOf library specificIncomeFromCA_23736_3Code specificIncomeFromCA_23736_3Plan
      .specificIncomeFromCA_23736_3 .specificIncomeFromCA_23736_3 specificIncomeFromCA_23736_3_every_paragraph (.byCA_195_165 (⟨⟨"earthquake", ⟨2010, 1, 9⟩, "Humboldt", 2009, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨2010, 1, 10⟩), (.some ⟨2010, 1, 10⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_195_168 => interpretationOf library specificIncomeFromCA_23736_3Code specificIncomeFromCA_23736_3Plan
      .specificIncomeFromCA_23736_3 .specificIncomeFromCA_23736_3 specificIncomeFromCA_23736_3_every_paragraph (.byCA_195_168 (⟨⟨"winter-storm-start", ⟨2010, 1, 1⟩, "Calaveras", 2009, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨2010, 1, 2⟩), (.some ⟨2010, 1, 2⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_195_171 => interpretationOf library specificIncomeFromCA_23736_3Code specificIncomeFromCA_23736_3Plan
      .specificIncomeFromCA_23736_3 .specificIncomeFromCA_23736_3 specificIncomeFromCA_23736_3_every_paragraph (.byCA_195_171 (⟨⟨"earthquake", ⟨2010, 4, 4⟩, "Imperial", 2009, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨2010, 4, 5⟩), (.some ⟨2010, 4, 5⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_195_177 => interpretationOf library specificIncomeFromCA_23736_3Code specificIncomeFromCA_23736_3Plan
      .specificIncomeFromCA_23736_3 .specificIncomeFromCA_23736_3 specificIncomeFromCA_23736_3_every_paragraph (.byCA_195_177 (⟨⟨"explosion-fire", ⟨2010, 9, 9⟩, "San Mateo", 2010, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨2010, 12, 5⟩), (.some ⟨2010, 12, 5⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_195_2 => interpretationOf library specificIncomeFromCA_195_2Code specificIncomeFromCA_195_2Plan
      .specificIncomeFromCA_195_2 .specificIncomeFromCA_195_2 specificIncomeFromCA_195_2_every_paragraph (.byCA_195_2 (⟨⟨"flood", ⟨1992, 2, 1⟩, "County", 1991, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨1992, 2, 2⟩), (.some ⟨1992, 2, 2⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_195_3 => interpretationOf library specificIncomeFromCA_195_2Code specificIncomeFromCA_195_2Plan
      .specificIncomeFromCA_195_2 .specificIncomeFromCA_195_2 specificIncomeFromCA_195_2_every_paragraph (.byCA_195_3 (⟨⟨"flood", ⟨1992, 2, 1⟩, "County", 1991, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨1992, 2, 2⟩), (.some ⟨1992, 2, 2⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_195_4 => interpretationOf library specificIncomeFromCA_195_2Code specificIncomeFromCA_195_2Plan
      .specificIncomeFromCA_195_2 .specificIncomeFromCA_195_2 specificIncomeFromCA_195_2_every_paragraph (.byCA_195_4 (⟨⟨"flood", ⟨1992, 2, 1⟩, "County", 1991, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨1992, 2, 2⟩), (.some ⟨1992, 2, 2⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_195_5 => interpretationOf library specificIncomeFromCA_195_2Code specificIncomeFromCA_195_2Plan
      .specificIncomeFromCA_195_2 .specificIncomeFromCA_195_2 specificIncomeFromCA_195_2_every_paragraph (.byCA_195_5 (⟨⟨"earthquake", ⟨1992, 4, 1⟩, "County", 1992, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨1992, 12, 5⟩), (.some ⟨1992, 12, 5⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_195_6 => interpretationOf library specificIncomeFromCA_195_2Code specificIncomeFromCA_195_2Plan
      .specificIncomeFromCA_195_2 .specificIncomeFromCA_195_2 specificIncomeFromCA_195_2_every_paragraph (.byCA_195_6 (⟨⟨"earthquake", ⟨1992, 4, 1⟩, "County", 1992, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨1992, 12, 5⟩), (.some ⟨1992, 12, 5⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_195_71 => interpretationOf library specificIncomeFromCA_195_2Code specificIncomeFromCA_195_2Plan
      .specificIncomeFromCA_195_2 .specificIncomeFromCA_195_2 specificIncomeFromCA_195_2_every_paragraph (.byCA_195_71 (⟨⟨"quake-related", ⟨1994, 1, 17⟩, "Los Angeles", 1993, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨1994, 1, 18⟩), (.some ⟨1994, 1, 18⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_195_72 => interpretationOf library specificIncomeFromCA_195_2Code specificIncomeFromCA_195_2Plan
      .specificIncomeFromCA_195_2 .specificIncomeFromCA_195_2 specificIncomeFromCA_195_2_every_paragraph (.byCA_195_72 (⟨⟨"quake-related", ⟨1994, 1, 17⟩, "Los Angeles", 1993, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨1994, 1, 18⟩), (.some ⟨1994, 1, 18⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_195_73 => interpretationOf library specificIncomeFromCA_195_2Code specificIncomeFromCA_195_2Plan
      .specificIncomeFromCA_195_2 .specificIncomeFromCA_195_2 specificIncomeFromCA_195_2_every_paragraph (.byCA_195_73 (⟨⟨"quake-related", ⟨1994, 1, 17⟩, "Los Angeles", 1993, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨1994, 1, 18⟩), (.some ⟨1994, 1, 18⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_195_77 => interpretationOf library specificIncomeFromCA_195_2Code specificIncomeFromCA_195_2Plan
      .specificIncomeFromCA_195_2 .specificIncomeFromCA_195_2 specificIncomeFromCA_195_2_every_paragraph (.byCA_195_77 (⟨⟨"storm-related", ⟨1996, 12, 1⟩, "County", 1996, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨1996, 12, 5⟩), (.some ⟨1996, 12, 5⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_195_78 => interpretationOf library specificIncomeFromCA_195_2Code specificIncomeFromCA_195_2Plan
      .specificIncomeFromCA_195_2 .specificIncomeFromCA_195_2 specificIncomeFromCA_195_2_every_paragraph (.byCA_195_78 (⟨⟨"storm-related", ⟨1996, 12, 1⟩, "County", 1996, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨1996, 12, 5⟩), (.some ⟨1996, 12, 5⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_195_79 => interpretationOf library specificIncomeFromCA_195_2Code specificIncomeFromCA_195_2Plan
      .specificIncomeFromCA_195_2 .specificIncomeFromCA_195_2 specificIncomeFromCA_195_2_every_paragraph (.byCA_195_79 (⟨⟨"storm-related", ⟨1996, 12, 1⟩, "County", 1996, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨1996, 12, 5⟩), (.some ⟨1996, 12, 5⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_195_7 => interpretationOf library specificIncomeFromCA_195_2Code specificIncomeFromCA_195_2Plan
      .specificIncomeFromCA_195_2 .specificIncomeFromCA_195_2 specificIncomeFromCA_195_2_every_paragraph (.byCA_195_7 (⟨⟨"earthquake", ⟨1992, 4, 1⟩, "County", 1992, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨1992, 12, 5⟩), (.some ⟨1992, 12, 5⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_195_80 => interpretationOf library specificIncomeFromCA_195_2Code specificIncomeFromCA_195_2Plan
      .specificIncomeFromCA_195_2 .specificIncomeFromCA_195_2 specificIncomeFromCA_195_2_every_paragraph (.byCA_195_80 (⟨⟨"storm-related", ⟨1998, 2, 1⟩, "County", 1997, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨1998, 2, 2⟩), (.some ⟨1998, 2, 2⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_195_81 => interpretationOf library specificIncomeFromCA_195_2Code specificIncomeFromCA_195_2Plan
      .specificIncomeFromCA_195_2 .specificIncomeFromCA_195_2 specificIncomeFromCA_195_2_every_paragraph (.byCA_195_81 (⟨⟨"storm-related", ⟨1998, 2, 1⟩, "County", 1997, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨1998, 2, 2⟩), (.some ⟨1998, 2, 2⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_195_82 => interpretationOf library specificIncomeFromCA_195_2Code specificIncomeFromCA_195_2Plan
      .specificIncomeFromCA_195_2 .specificIncomeFromCA_195_2 specificIncomeFromCA_195_2_every_paragraph (.byCA_195_82 (⟨⟨"storm-related", ⟨1998, 2, 1⟩, "County", 1997, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨1998, 2, 2⟩), (.some ⟨1998, 2, 2⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_195_83 => interpretationOf library specificIncomeFromCA_195_2Code specificIncomeFromCA_195_2Plan
      .specificIncomeFromCA_195_2 .specificIncomeFromCA_195_2 specificIncomeFromCA_195_2_every_paragraph (.byCA_195_83 (⟨⟨"freeze-related-winter", ⟨1998, 7, 1⟩, "County", 1998, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨1998, 12, 5⟩), (.some ⟨1998, 12, 5⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_195_84 => interpretationOf library specificIncomeFromCA_195_2Code specificIncomeFromCA_195_2Plan
      .specificIncomeFromCA_195_2 .specificIncomeFromCA_195_2 specificIncomeFromCA_195_2_every_paragraph (.byCA_195_84 (⟨⟨"freeze-related-winter", ⟨1998, 7, 1⟩, "County", 1998, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨1998, 12, 5⟩), (.some ⟨1998, 12, 5⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_195_85 => interpretationOf library specificIncomeFromCA_195_2Code specificIncomeFromCA_195_2Plan
      .specificIncomeFromCA_195_2 .specificIncomeFromCA_195_2 specificIncomeFromCA_195_2_every_paragraph (.byCA_195_85 (⟨⟨"freeze-related-winter", ⟨1998, 7, 1⟩, "County", 1998, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨1998, 12, 5⟩), (.some ⟨1998, 12, 5⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_195_86 => interpretationOf library specificIncomeFromCA_195_2Code specificIncomeFromCA_195_2Plan
      .specificIncomeFromCA_195_2 .specificIncomeFromCA_195_2 specificIncomeFromCA_195_2_every_paragraph (.byCA_195_86 (⟨⟨"earthquake", ⟨2000, 9, 1⟩, "Napa", 2000, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨2000, 12, 5⟩), (.some ⟨2000, 12, 5⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_195_87 => interpretationOf library specificIncomeFromCA_195_2Code specificIncomeFromCA_195_2Plan
      .specificIncomeFromCA_195_2 .specificIncomeFromCA_195_2 specificIncomeFromCA_195_2_every_paragraph (.byCA_195_87 (⟨⟨"earthquake", ⟨2000, 9, 1⟩, "Napa", 2000, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨2000, 12, 5⟩), (.some ⟨2000, 12, 5⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_195_88 => interpretationOf library specificIncomeFromCA_195_2Code specificIncomeFromCA_195_2Plan
      .specificIncomeFromCA_195_2 .specificIncomeFromCA_195_2 specificIncomeFromCA_195_2_every_paragraph (.byCA_195_88 (⟨⟨"earthquake", ⟨2000, 9, 1⟩, "Napa", 2000, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨2000, 12, 5⟩), (.some ⟨2000, 12, 5⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_195_89 => interpretationOf library specificIncomeFromCA_195_2Code specificIncomeFromCA_195_2Plan
      .specificIncomeFromCA_195_2 .specificIncomeFromCA_195_2 specificIncomeFromCA_195_2_every_paragraph (.byCA_195_89 (⟨⟨"fire", ⟨2003, 10, 1⟩, "Los Angeles", 2003, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨2003, 12, 5⟩), (.some ⟨2003, 12, 5⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_195_90 => interpretationOf library specificIncomeFromCA_195_2Code specificIncomeFromCA_195_2Plan
      .specificIncomeFromCA_195_2 .specificIncomeFromCA_195_2 specificIncomeFromCA_195_2_every_paragraph (.byCA_195_90 (⟨⟨"fire", ⟨2003, 10, 1⟩, "Los Angeles", 2003, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨2003, 12, 5⟩), (.some ⟨2003, 12, 5⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_195_91 => interpretationOf library specificIncomeFromCA_195_2Code specificIncomeFromCA_195_2Plan
      .specificIncomeFromCA_195_2 .specificIncomeFromCA_195_2 specificIncomeFromCA_195_2_every_paragraph (.byCA_195_91 (⟨⟨"fire", ⟨2003, 10, 1⟩, "Los Angeles", 2003, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨2003, 12, 5⟩), (.some ⟨2003, 12, 5⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_195_93 => interpretationOf library specificIncomeFromCA_195_2Code specificIncomeFromCA_195_2Plan
      .specificIncomeFromCA_195_2 .specificIncomeFromCA_195_2 specificIncomeFromCA_195_2_every_paragraph (.byCA_195_93 (⟨⟨"flooding-rain", ⟨2004, 12, 1⟩, "Kern", 2004, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨2004, 12, 5⟩), (.some ⟨2004, 12, 5⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_195_96 => interpretationOf library specificIncomeFromCA_195_96Code specificIncomeFromCA_195_96Plan
      .specificIncomeFromCA_195_96 .specificIncomeFromCA_195_96 specificIncomeFromCA_195_96_every_paragraph (.byCA_195_96 (⟨⟨"wildfire", ⟨2004, 8, 1⟩, "Shasta", 2004, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨2004, 12, 5⟩), (.some ⟨2004, 12, 5⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_195_99 => interpretationOf library specificIncomeFromCA_195_96Code specificIncomeFromCA_195_96Plan
      .specificIncomeFromCA_195_96 .specificIncomeFromCA_195_96 specificIncomeFromCA_195_96_every_paragraph (.byCA_195_99 (⟨⟨"flooding-rain", ⟨2004, 12, 1⟩, "Orange", 2004, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨2004, 12, 5⟩), (.some ⟨2004, 12, 5⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_196_1 => interpretationOf library specificIncomeFromCA_195_96Code specificIncomeFromCA_195_96Plan
      .specificIncomeFromCA_195_96 .specificIncomeFromCA_195_96 specificIncomeFromCA_195_96_every_paragraph (.byCA_196_1 (⟨⟨"riot", ⟨1992, 4, 1⟩, "County", 1992, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨1992, 12, 5⟩), (.some ⟨1992, 12, 5⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_196_2 => interpretationOf library specificIncomeFromCA_195_96Code specificIncomeFromCA_195_96Plan
      .specificIncomeFromCA_195_96 .specificIncomeFromCA_195_96 specificIncomeFromCA_195_96_every_paragraph (.byCA_196_2 (⟨⟨"riot", ⟨1992, 4, 1⟩, "County", 1992, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨1992, 12, 5⟩), (.some ⟨1992, 12, 5⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_196_3 => interpretationOf library specificIncomeFromCA_195_96Code specificIncomeFromCA_195_96Plan
      .specificIncomeFromCA_195_96 .specificIncomeFromCA_195_96 specificIncomeFromCA_195_96_every_paragraph (.byCA_196_3 (⟨⟨"riot", ⟨1992, 4, 1⟩, "County", 1992, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨1992, 12, 5⟩), (.some ⟨1992, 12, 5⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_196_5 => interpretationOf library specificIncomeFromCA_195_96Code specificIncomeFromCA_195_96Plan
      .specificIncomeFromCA_195_96 .specificIncomeFromCA_195_96 specificIncomeFromCA_195_96_every_paragraph (.byCA_196_5 (⟨⟨"Oakland-Berkeley", ⟨1991, 10, 1⟩, "County", 1991, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨1991, 12, 5⟩), (.some ⟨1991, 12, 5⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_196_61 => interpretationOf library specificIncomeFromCA_195_96Code specificIncomeFromCA_195_96Plan
      .specificIncomeFromCA_195_96 .specificIncomeFromCA_195_96 specificIncomeFromCA_195_96_every_paragraph (.byCA_196_61 (⟨⟨"storm-related", ⟨1993, 1, 1⟩, "Alpine", 1992, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨1993, 1, 2⟩), (.some ⟨1993, 1, 2⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_196_62 => interpretationOf library specificIncomeFromCA_195_96Code specificIncomeFromCA_195_96Plan
      .specificIncomeFromCA_195_96 .specificIncomeFromCA_195_96 specificIncomeFromCA_195_96_every_paragraph (.byCA_196_62 (⟨⟨"storm-related", ⟨1993, 1, 1⟩, "Alpine", 1992, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨1993, 1, 2⟩), (.some ⟨1993, 1, 2⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_196_63 => interpretationOf library specificIncomeFromCA_195_96Code specificIncomeFromCA_195_96Plan
      .specificIncomeFromCA_195_96 .specificIncomeFromCA_195_96 specificIncomeFromCA_195_96_every_paragraph (.byCA_196_63 (⟨⟨"storm-related", ⟨1993, 1, 1⟩, "Alpine", 1992, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨1993, 1, 2⟩), (.some ⟨1993, 1, 2⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_196_65 => interpretationOf library specificIncomeFromCA_195_96Code specificIncomeFromCA_195_96Plan
      .specificIncomeFromCA_195_96 .specificIncomeFromCA_195_96 specificIncomeFromCA_195_96_every_paragraph (.byCA_196_65 (⟨⟨"Fountain", ⟨1992, 8, 1⟩, "Shasta", 1992, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨1992, 12, 5⟩), (.some ⟨1992, 12, 5⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_196_66 => interpretationOf library specificIncomeFromCA_195_96Code specificIncomeFromCA_195_96Plan
      .specificIncomeFromCA_195_96 .specificIncomeFromCA_195_96 specificIncomeFromCA_195_96_every_paragraph (.byCA_196_66 (⟨⟨"Fountain", ⟨1992, 8, 1⟩, "Shasta", 1992, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨1992, 12, 5⟩), (.some ⟨1992, 12, 5⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_196_67 => interpretationOf library specificIncomeFromCA_195_96Code specificIncomeFromCA_195_96Plan
      .specificIncomeFromCA_195_96 .specificIncomeFromCA_195_96 specificIncomeFromCA_195_96_every_paragraph (.byCA_196_67 (⟨⟨"Fountain", ⟨1992, 8, 1⟩, "Shasta", 1992, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨1992, 12, 5⟩), (.some ⟨1992, 12, 5⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_196_7 => interpretationOf library specificIncomeFromCA_195_96Code specificIncomeFromCA_195_96Plan
      .specificIncomeFromCA_195_96 .specificIncomeFromCA_195_96 specificIncomeFromCA_195_96_every_paragraph (.byCA_196_7 (⟨⟨"quake", ⟨1992, 6, 1⟩, "San Bernardino", 1992, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨1992, 12, 5⟩), (.some ⟨1992, 12, 5⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_196_8 => interpretationOf library specificIncomeFromCA_195_96Code specificIncomeFromCA_195_96Plan
      .specificIncomeFromCA_195_96 .specificIncomeFromCA_195_96 specificIncomeFromCA_195_96_every_paragraph (.byCA_196_8 (⟨⟨"quake", ⟨1992, 6, 1⟩, "San Bernardino", 1992, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨1992, 12, 5⟩), (.some ⟨1992, 12, 5⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_196_91 => interpretationOf library specificIncomeFromCA_195_96Code specificIncomeFromCA_195_96Plan
      .specificIncomeFromCA_195_96 .specificIncomeFromCA_195_96 specificIncomeFromCA_195_96_every_paragraph (.byCA_196_91 (⟨⟨"storm-related", ⟨1995, 1, 1⟩, "County", 1994, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨1995, 1, 2⟩), (.some ⟨1995, 1, 2⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_196_92 => interpretationOf library specificIncomeFromCA_195_96Code specificIncomeFromCA_195_96Plan
      .specificIncomeFromCA_195_96 .specificIncomeFromCA_195_96 specificIncomeFromCA_195_96_every_paragraph (.byCA_196_92 (⟨⟨"storm-related", ⟨1995, 1, 1⟩, "County", 1994, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨1995, 1, 2⟩), (.some ⟨1995, 1, 2⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_196_94 => interpretationOf library specificIncomeFromCA_195_96Code specificIncomeFromCA_195_96Plan
      .specificIncomeFromCA_195_96 .specificIncomeFromCA_195_96 specificIncomeFromCA_195_96_every_paragraph (.byCA_196_94 (⟨⟨"fire-related", ⟨1993, 10, 1⟩, "Los Angeles", 1993, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨1993, 12, 5⟩), (.some ⟨1993, 12, 5⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_196_95 => interpretationOf library specificIncomeFromCA_195_96Code specificIncomeFromCA_195_96Plan
      .specificIncomeFromCA_195_96 .specificIncomeFromCA_195_96 specificIncomeFromCA_195_96_every_paragraph (.byCA_196_95 (⟨⟨"fire-related", ⟨1993, 10, 1⟩, "Los Angeles", 1993, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨1993, 12, 5⟩), (.some ⟨1993, 12, 5⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_196_96 => interpretationOf library specificIncomeFromCA_195_96Code specificIncomeFromCA_195_96Plan
      .specificIncomeFromCA_195_96 .specificIncomeFromCA_195_96 specificIncomeFromCA_195_96_every_paragraph (.byCA_196_96 (⟨⟨"fire-related", ⟨1993, 10, 1⟩, "Los Angeles", 1993, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨1993, 12, 5⟩), (.some ⟨1993, 12, 5⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_196_97 => interpretationOf library specificIncomeFromCA_195_96Code specificIncomeFromCA_195_96Plan
      .specificIncomeFromCA_195_96 .specificIncomeFromCA_195_96 specificIncomeFromCA_195_96_every_paragraph (.byCA_196_97 (⟨⟨"fire-related", ⟨1994, 8, 1⟩, "San Luis Obispo", 1994, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨1994, 12, 5⟩), (.some ⟨1994, 12, 5⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_196_98 => interpretationOf library specificIncomeFromCA_195_96Code specificIncomeFromCA_195_96Plan
      .specificIncomeFromCA_195_96 .specificIncomeFromCA_195_96 specificIncomeFromCA_195_96_every_paragraph (.byCA_196_98 (⟨⟨"fire-related", ⟨1994, 8, 1⟩, "San Luis Obispo", 1994, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨1994, 12, 5⟩), (.some ⟨1994, 12, 5⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_196_99 => interpretationOf library specificIncomeFromCA_195_96Code specificIncomeFromCA_195_96Plan
      .specificIncomeFromCA_195_96 .specificIncomeFromCA_195_96 specificIncomeFromCA_195_96_every_paragraph (.byCA_196_99 (⟨⟨"fire-related", ⟨1994, 8, 1⟩, "San Luis Obispo", 1994, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨1994, 12, 5⟩), (.some ⟨1994, 12, 5⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_196_9 => interpretationOf library specificIncomeFromCA_195_96Code specificIncomeFromCA_195_96Plan
      .specificIncomeFromCA_195_96 .specificIncomeFromCA_195_96 specificIncomeFromCA_195_96_every_paragraph (.byCA_196_9 (⟨⟨"quake", ⟨1992, 6, 1⟩, "San Bernardino", 1992, true⟩, ⟨480, 0, 320, 0, 0⟩, 800, (.some ⟨1992, 12, 5⟩), (.some ⟨1992, 12, 5⟩), [], 800, ⟨511, 0, 322, 0, 0⟩⟩))
  | .byCA_198_1 => interpretationOf library specificIncomeFromCA_195_96Code specificIncomeFromCA_195_96Plan
      .specificIncomeFromCA_195_96 .specificIncomeFromCA_195_96 specificIncomeFromCA_195_96_every_paragraph (.byCA_198_1 ((true, (⟨1989, 12, 10⟩, 1988))))
  | .byCA_100_2 => interpretationOf library specificInsuranceCode specificInsurancePlan
      .specificInsurance .specificInsurance specificInsurance_every_paragraph (.byCA_100_2 ((20251231, true)))
  | .byCA_100_4 => interpretationOf library specificInsuranceCode specificInsurancePlan
      .specificInsurance .specificInsurance specificInsurance_every_paragraph (.byCA_100_4 ((18, (18, true))))
  | .byCA_95_4 => interpretationOf library specificInsuranceCode specificInsurancePlan
      .specificInsurance .specificInsurance specificInsurance_every_paragraph (.byCA_95_4 ((125, 125)))
  | .byCA_96_19 => interpretationOf library specificInsuranceCode specificInsurancePlan
      .specificInsurance .specificInsurance specificInsurance_every_paragraph (.byCA_96_19 (⟨"Riverside", 0, true, true, none⟩))
  | .byCA_96_24 => interpretationOf library specificInsuranceCode specificInsurancePlan
      .specificInsurance .specificInsurance specificInsurance_every_paragraph (.byCA_96_24 (⟨"San Benito", 0, true, true, none⟩))
  | .byCA_96_25 => interpretationOf library specificInsuranceCode specificInsurancePlan
      .specificInsurance .specificInsurance specificInsurance_every_paragraph (.byCA_96_25 (⟨"Plumas", 0, true, true, none⟩))
  | .byCA_96_27 => interpretationOf library specificInsuranceCode specificInsurancePlan
      .specificInsurance .specificInsurance specificInsurance_every_paragraph (.byCA_96_27 (⟨"Santa Clara", 1994, true, true, none⟩))
  | .byCA_96_52 => interpretationOf library specificInsuranceCode specificInsurancePlan
      .specificInsurance .specificInsurance specificInsurance_every_paragraph (.byCA_96_52 (⟨"Santa Barbara", 1994, true, true, none⟩))
  | .byCA_96_7 => interpretationOf library specificInsuranceCode specificInsurancePlan
      .specificInsurance .specificInsurance specificInsurance_every_paragraph (.byCA_96_7 ((true, 125)))
  | .byCA_96_81 => interpretationOf library specificInsuranceCode specificInsurancePlan
      .specificInsurance .specificInsurance specificInsurance_every_paragraph (.byCA_96_81 (⟨"96.81", 0, false, false, (.some ⟨1993, 7, 2⟩)⟩))
  | .byCA_97_22 => interpretationOf library specificInsuranceCode specificInsurancePlan
      .specificInsurance .specificInsurance specificInsurance_every_paragraph (.byCA_97_22 (⟨true, true, true, true, true, true, true, true, true, true, true, true, true, true⟩))
  | .byCA_97_32 => interpretationOf library specificInsuranceCode specificInsurancePlan
      .specificInsurance .specificInsurance specificInsurance_every_paragraph (.byCA_97_32 (⟨true, true, true, true, true, true, true, true, true, true, true, true, true, true⟩))
  | .byCA_97_35 => interpretationOf library specificInsuranceCode specificInsurancePlan
      .specificInsurance .specificInsurance specificInsurance_every_paragraph (.byCA_97_35 (⟨⟨true, true, true, true, true, true, true, true, true, true, true, true, true, true⟩, 125, 125, 125, 125, 125, 125, 125, 125, true⟩))
  | .byCA_97_401 => interpretationOf library specificInsuranceCode specificInsurancePlan
      .specificInsurance .specificInsurance specificInsurance_every_paragraph (.byCA_97_401 ((⟨2025, 5, 15⟩, 125)))
  | .byCA_97_75 => interpretationOf library specificInsuranceCode specificInsurancePlan
      .specificInsurance .specificInsurance specificInsurance_every_paragraph (.byCA_97_75 ((2025, 2025)))
  | .byCA_97_77 => interpretationOf library specificInsuranceCode specificInsurancePlan
      .specificInsurance .specificInsurance specificInsurance_every_paragraph (.byCA_97_77 ((⟨2004, 7, 1⟩, true)))
  | .byCA_98_03 => interpretationOf library specificInsuranceCode specificInsurancePlan
      .specificInsurance .specificInsurance specificInsurance_every_paragraph (.byCA_98_03 (⟨"Foster City", "Foster City", ⟨2025, 1, 1⟩, true, ⟨0, 0, 0⟩, 0, ⟨0, 0, 0⟩, true, 0, 0, 0, 0, 0, 0, true, true⟩))
  | .byUS_9834 => interpretationOf library specificInsuranceCode specificInsurancePlan
      .specificInsurance .specificInsurance specificInsurance_every_paragraph (.byUS_9834 (⟨(.chapter100 30 125 true true true), 125, 92, 125, true, true, true, true, true, 2025, 125, true⟩))
  | .byCA_12001 => interpretationOf library specificInsuranceCode specificInsurancePlan
      .specificInsurance .specificInsurance specificInsurance_every_paragraph (.byCA_12001 ((true, true)))
  | .byCA_12071 => interpretationOf library specificInsuranceCode specificInsurancePlan
      .specificInsurance .specificInsurance specificInsurance_every_paragraph (.byCA_12071 (⟨true, true, true, true, true, true⟩))
  | .byCA_12072 => interpretationOf library specificInsuranceCode specificInsurancePlan
      .specificInsurance .specificInsurance specificInsurance_every_paragraph (.byCA_12072 (⟨2025, 180000, 1200000, 30000, 10000, 60000, 60000, 60000, 350000, 30000, 405000, 6000, 200000, 2500000, 10000⟩))
  | .byCA_12075 => interpretationOf library specificInsuranceCode specificInsurancePlan
      .specificInsurance .specificInsurance specificInsurance_every_paragraph (.byCA_12075 (⟨2025, 180000, 1200000, 30000, 10000, 60000, 60000, 60000, 350000, 30000, 405000, 6000, 200000, 2500000, 10000⟩))
  | .byCA_12076 => interpretationOf library specificInsuranceCode specificInsurancePlan
      .specificInsurance .specificInsurance specificInsurance_every_paragraph (.byCA_12076 (⟨2025, 180000, 1200000, 30000, 10000, 60000, 60000, 60000, 350000, 30000, 405000, 6000, 200000, 2500000, 10000⟩))
  | .byCA_12077 => interpretationOf library specificInsuranceCode specificInsurancePlan
      .specificInsurance .specificInsurance specificInsurance_every_paragraph (.byCA_12077 (⟨2025, 180000, 1200000, 30000, 10000, 60000, 60000, 60000, 350000, 30000, 405000, 6000, 200000, 2500000, 10000⟩))
  | .byCA_12078 => interpretationOf library specificInsuranceCode specificInsurancePlan
      .specificInsurance .specificInsurance specificInsurance_every_paragraph (.byCA_12078 (⟨2025, 180000, 1200000, 30000, 10000, 60000, 60000, 60000, 350000, 30000, 405000, 6000, 200000, 2500000, 10000⟩))
  | .byCA_12101 => interpretationOf library specificInsuranceFromCA_12101Code specificInsuranceFromCA_12101Plan
      .specificInsuranceFromCA_12101 .specificInsuranceFromCA_12101 specificInsuranceFromCA_12101_every_paragraph (.byCA_12101 (⟨3, (.cons ⟨2025, 180000, 1200000, 30000, 10000, 60000, 60000, 60000, 350000, 30000, 405000, 6000, 200000, 2500000, 10000⟩ (.cons ⟨2024, 200000, 1000000, 30000, 10000, 60000, 60000, 60000, 750000, 30000, 280000, 6000, 200000, 2500000, 10000⟩ (.cons ⟨2023, 100000, 800000, 30000, 10000, 60000, 60000, 60000, 250000, 30000, 120000, 6000, 200000, 2500000, 10000⟩ []))), true⟩))
  | .byCA_12102 => interpretationOf library specificInsuranceFromCA_12101Code specificInsuranceFromCA_12101Plan
      .specificInsuranceFromCA_12101 .specificInsuranceFromCA_12101 specificInsuranceFromCA_12101_every_paragraph (.byCA_12102 (.realEstate))
  | .byCA_12105 => interpretationOf library specificInsuranceFromCA_12101Code specificInsuranceFromCA_12101Plan
      .specificInsuranceFromCA_12101 .specificInsuranceFromCA_12101 specificInsuranceFromCA_12101_every_paragraph (.byCA_12105 (⟨3, (.cons ⟨2025, 180000, 1200000, 30000, 10000, 60000, 60000, 60000, 350000, 30000, 405000, 6000, 200000, 2500000, 10000⟩ (.cons ⟨2024, 200000, 1000000, 30000, 10000, 60000, 60000, 60000, 750000, 30000, 280000, 6000, 200000, 2500000, 10000⟩ (.cons ⟨2023, 100000, 800000, 30000, 10000, 60000, 60000, 60000, 250000, 30000, 120000, 6000, 200000, 2500000, 10000⟩ []))), true⟩))
  | .byCA_12106 => interpretationOf library specificInsuranceFromCA_12101Code specificInsuranceFromCA_12101Plan
      .specificInsuranceFromCA_12101 .specificInsuranceFromCA_12101 specificInsuranceFromCA_12101_every_paragraph (.byCA_12106 (⟨2025, 180000, 1200000, 30000, 10000, 60000, 60000, 60000, 350000, 30000, 405000, 6000, 200000, 2500000, 10000⟩))
  | .byCA_12221 => interpretationOf library specificInsuranceFromCA_12101Code specificInsuranceFromCA_12101Plan
      .specificInsuranceFromCA_12101 .specificInsuranceFromCA_12101 specificInsuranceFromCA_12101_every_paragraph (.byCA_12221 (⟨true, true, none, true, true, true, .other, 125, 125⟩))
  | .byCA_12222 => interpretationOf library specificInsuranceFromCA_12101Code specificInsuranceFromCA_12101Plan
      .specificInsuranceFromCA_12101 .specificInsuranceFromCA_12101 specificInsuranceFromCA_12101_every_paragraph (.byCA_12222 (⟨true, true, false, 125, 2025, 2025, 2025, 125⟩))
  | .byCA_12232 => interpretationOf library specificInsuranceFromCA_12101Code specificInsuranceFromCA_12101Plan
      .specificInsuranceFromCA_12101 .specificInsuranceFromCA_12101 specificInsuranceFromCA_12101_every_paragraph (.byCA_12232 (.interestDividend))
  | .byCA_12240 => interpretationOf library specificInsuranceFromCA_12101Code specificInsuranceFromCA_12101Plan
      .specificInsuranceFromCA_12101 .specificInsuranceFromCA_12101 specificInsuranceFromCA_12101_every_paragraph (.byCA_12240 (⟨.other, false, "7.2.7", 20130301, 650000, 75000⟩))
  | .byCA_12241 => interpretationOf library specificInsuranceFromCA_12101Code specificInsuranceFromCA_12101Plan
      .specificInsuranceFromCA_12101 .specificInsuranceFromCA_12101 specificInsuranceFromCA_12101_every_paragraph (.byCA_12241 (⟨.other, false, "7.2.7", 20130301, 650000, 75000⟩))
  | .byCA_12259 => interpretationOf library specificInsuranceFromCA_12101Code specificInsuranceFromCA_12101Plan
      .specificInsuranceFromCA_12101 .specificInsuranceFromCA_12101 specificInsuranceFromCA_12101_every_paragraph (.byCA_12259 (⟨.compensationFund, true, 125, 125, 125, 125, 125, true, true, 125, 125, 125, true, true⟩))
  | .byCA_12411 => interpretationOf library specificInsuranceFromCA_12101Code specificInsuranceFromCA_12101Plan
      .specificInsuranceFromCA_12101 .specificInsuranceFromCA_12101 specificInsuranceFromCA_12101_every_paragraph (.byCA_12411 (true))
  | .byCA_12424 => interpretationOf library specificInsuranceFromCA_12101Code specificInsuranceFromCA_12101Plan
      .specificInsuranceFromCA_12101 .specificInsuranceFromCA_12101 specificInsuranceFromCA_12101_every_paragraph (.byCA_12424 (⟨true, false, 125, 125, true, true, true, true⟩))
  | .byCA_12435 => interpretationOf library specificInsuranceFromCA_12101Code specificInsuranceFromCA_12101Plan
      .specificInsuranceFromCA_12101 .specificInsuranceFromCA_12101 specificInsuranceFromCA_12101_every_paragraph (.byCA_12435 (true))
  | .byCA_12682 => interpretationOf library specificInsuranceFromCA_12101Code specificInsuranceFromCA_12101Plan
      .specificInsuranceFromCA_12101 .specificInsuranceFromCA_12101 specificInsuranceFromCA_12101_every_paragraph (.byCA_12682 (true))
  | .byCA_12802 => interpretationOf library specificInsuranceFromCA_12101Code specificInsuranceFromCA_12101Plan
      .specificInsuranceFromCA_12101 .specificInsuranceFromCA_12101 specificInsuranceFromCA_12101_every_paragraph (.byCA_12802 (⟨⟨125, 125, 125⟩, true, 92, 92, true, true, true, true, true, 125⟩))
  | .byCA_12803 => interpretationOf library specificInsuranceFromCA_12101Code specificInsuranceFromCA_12101Plan
      .specificInsuranceFromCA_12101 .specificInsuranceFromCA_12101 specificInsuranceFromCA_12101_every_paragraph (.byCA_12803 (⟨⟨125, 125, 125⟩, true, 92, 92, true, true, true, true, true, 125⟩))
  | .byCA_12978 => interpretationOf library specificInsuranceFromCA_12101Code specificInsuranceFromCA_12101Plan
      .specificInsuranceFromCA_12101 .specificInsuranceFromCA_12101 specificInsuranceFromCA_12101_every_paragraph (.byCA_12978 (⟨2025, true, none, ⟨2025, 5, 15⟩, none, none, false, 125, 125, 125⟩))
  | .byCA_13103 => interpretationOf library specificInsuranceFromCA_12101Code specificInsuranceFromCA_12101Plan
      .specificInsuranceFromCA_12101 .specificInsuranceFromCA_12101 specificInsuranceFromCA_12101_every_paragraph (.byCA_13103 (⟨⟨2025, false, (.some ⟨2025, 5, 15⟩), ⟨2025, 5, 15⟩, (.some ⟨2025, 5, 15⟩), (.some ⟨2025, 5, 15⟩), true, 125, 125, 125⟩, ⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, (.some ⟨2025, 5, 15⟩), true, true, true, true, 125, 125, 125, true⟩))
  | .byCA_13104 => interpretationOf library specificInsuranceFromCA_12101Code specificInsuranceFromCA_12101Plan
      .specificInsuranceFromCA_12101 .specificInsuranceFromCA_12101 specificInsuranceFromCA_12101_every_paragraph (.byCA_13104 (⟨⟨1940, true, none, ⟨1980, 7, 8⟩, none, none, true, 1940, 1940, 1940⟩, ⟨1980, 7, 8⟩, ⟨2026, 12, 31⟩, none, true, true, true, true, 1940, 1940, 1940, true⟩))
  | .byCA_13151 => interpretationOf library specificInsuranceFromCA_12101Code specificInsuranceFromCA_12101Plan
      .specificInsuranceFromCA_12101 .specificInsuranceFromCA_12101 specificInsuranceFromCA_12101_every_paragraph (.byCA_13151 (⟨125, 125, 125⟩))

def catalog : List Code := [
  .byCA_23736_3, .byCA_23736_4, .byCA_23741, .byCA_19512, .byCA_19516,
  .byCA_19778, .byCA_182, .byCA_183, .byCA_195_102, .byCA_195_105,
  .byCA_195_108, .byCA_195_111, .byCA_195_117, .byCA_195_121, .byCA_195_124,
  .byCA_195_129, .byCA_195_132, .byCA_195_135, .byCA_195_138, .byCA_195_141,
  .byCA_195_144, .byCA_195_165, .byCA_195_168, .byCA_195_171, .byCA_195_177,
  .byCA_195_2, .byCA_195_3, .byCA_195_4, .byCA_195_5, .byCA_195_6,
  .byCA_195_71, .byCA_195_72, .byCA_195_73, .byCA_195_77, .byCA_195_78,
  .byCA_195_79, .byCA_195_7, .byCA_195_80, .byCA_195_81, .byCA_195_82,
  .byCA_195_83, .byCA_195_84, .byCA_195_85, .byCA_195_86, .byCA_195_87,
  .byCA_195_88, .byCA_195_89, .byCA_195_90, .byCA_195_91, .byCA_195_93,
  .byCA_195_96, .byCA_195_99, .byCA_196_1, .byCA_196_2, .byCA_196_3,
  .byCA_196_5, .byCA_196_61, .byCA_196_62, .byCA_196_63, .byCA_196_65,
  .byCA_196_66, .byCA_196_67, .byCA_196_7, .byCA_196_8, .byCA_196_91,
  .byCA_196_92, .byCA_196_94, .byCA_196_95, .byCA_196_96, .byCA_196_97,
  .byCA_196_98, .byCA_196_99, .byCA_196_9, .byCA_198_1, .byCA_100_2,
  .byCA_100_4, .byCA_95_4, .byCA_96_19, .byCA_96_24, .byCA_96_25,
  .byCA_96_27, .byCA_96_52, .byCA_96_7, .byCA_96_81, .byCA_97_22,
  .byCA_97_32, .byCA_97_35, .byCA_97_401, .byCA_97_75, .byCA_97_77,
  .byCA_98_03, .byUS_9834, .byCA_12001, .byCA_12071, .byCA_12072,
  .byCA_12075, .byCA_12076, .byCA_12077, .byCA_12078, .byCA_12101,
  .byCA_12102, .byCA_12105, .byCA_12106, .byCA_12221, .byCA_12222,
  .byCA_12232, .byCA_12240, .byCA_12241, .byCA_12259, .byCA_12411,
  .byCA_12424, .byCA_12435, .byCA_12682, .byCA_12802, .byCA_12803,
  .byCA_12978, .byCA_13103, .byCA_13104, .byCA_13151]
end TaxLaw.SingleDecisionsSpecificIncomeFromCA_23736_3Law
