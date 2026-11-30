import TaxLaw.SectionDecisionsEnactConformRules
namespace TaxLaw.SectionDecisionsEnactConformLaw
open Lean
open TaxLaw.SectionDecisionsLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def enactConformCode : EnactConformInput → Code
  | .readCA_17001 .. => .readCA_17001
  | .readCA_17003 .. => .readCA_17003
  | .readCA_17004 .. => .readCA_17004
  | .readCA_17006 .. => .readCA_17006
  | .readCA_17012 .. => .readCA_17012
  | .readCA_17020_11 .. => .readCA_17020_11
  | .readCA_17020_1 .. => .readCA_17020_1
  | .readCA_17020_2 .. => .readCA_17020_2
  | .readCA_17020_3 .. => .readCA_17020_3
  | .readCA_17020_4 .. => .readCA_17020_4
  | .readCA_17020_9 .. => .readCA_17020_9
  | .readCA_17020 .. => .readCA_17020
  | .readCA_17021 .. => .readCA_17021
  | .readCA_17022 .. => .readCA_17022
  | .readCA_17023 .. => .readCA_17023
  | .readCA_17024 .. => .readCA_17024
  | .readCA_17029 .. => .readCA_17029
  | .readCA_17032 .. => .readCA_17032
  | .readCA_17035 .. => .readCA_17035
  | .readCA_17036 .. => .readCA_17036
  | .readCA_17039_1 .. => .readCA_17039_1
  | .readCA_23001 .. => .readCA_23001
  | .readCA_23002 .. => .readCA_23002
  | .readCA_23004 .. => .readCA_23004
  | .readCA_23033 .. => .readCA_23033
  | .readCA_23035 .. => .readCA_23035
  | .readCA_23036_1 .. => .readCA_23036_1
  | .readCA_23037 .. => .readCA_23037

theorem enactConform_every_paragraph (x : EnactConformInput) :
    coveredRows (enactConformPlan x) (enactConformCode x).words ∧
    consequence ⟨enactConformCode x,some true,.enactConform x⟩ = .effect (.enactConform (decidePlan (enactConformPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactConformFromCA_23039Code : EnactConformFromCA_23039Input → Code
  | .readCA_23039 .. => .readCA_23039
  | .readCA_23040 .. => .readCA_23040
  | .readCA_23043_5 .. => .readCA_23043_5
  | .readCA_23044 .. => .readCA_23044
  | .readCA_23045_1 .. => .readCA_23045_1
  | .readCA_23045_2 .. => .readCA_23045_2
  | .readCA_23045_3 .. => .readCA_23045_3
  | .readCA_23045_4 .. => .readCA_23045_4
  | .readCA_23045_5 .. => .readCA_23045_5
  | .readCA_23048 .. => .readCA_23048
  | .readCA_23050 .. => .readCA_23050
  | .readCA_23051 .. => .readCA_23051
  | .readCA_23053 .. => .readCA_23053
  | .readCA_23056 .. => .readCA_23056
  | .readCA_23059 .. => .readCA_23059

theorem enactConformFromCA_23039_every_paragraph (x : EnactConformFromCA_23039Input) :
    coveredRows (enactConformFromCA_23039Plan x) (enactConformFromCA_23039Code x).words ∧
    consequence ⟨enactConformFromCA_23039Code x,some true,.enactConformFromCA_23039 x⟩ = .effect (.enactConformFromCA_23039 (decidePlan (enactConformFromCA_23039Plan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactCountyDeferralCode : EnactCountyDeferralInput → Code
  | .readCA_20800 .. => .readCA_20800
  | .readCA_20805 .. => .readCA_20805
  | .readCA_20806 .. => .readCA_20806

theorem enactCountyDeferral_every_paragraph (x : EnactCountyDeferralInput) :
    coveredRows (enactCountyDeferralPlan x) (enactCountyDeferralCode x).words ∧
    consequence ⟨enactCountyDeferralCode x,some true,.enactCountyDeferral x⟩ = .effect (.enactCountyDeferral (decidePlan (enactCountyDeferralPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactCountyEqualizationCode : EnactCountyEqualizationInput → Code
  | .readCA_1641 .. => .readCA_1641
  | .readCA_1716 .. => .readCA_1716
  | .readCA_1753 .. => .readCA_1753
  | .readCA_1756 .. => .readCA_1756
  | .readCA_2050 .. => .readCA_2050
  | .readCA_2052 .. => .readCA_2052
  | .readCA_2053 .. => .readCA_2053
  | .readCA_2055 .. => .readCA_2055

theorem enactCountyEqualization_every_paragraph (x : EnactCountyEqualizationInput) :
    coveredRows (enactCountyEqualizationPlan x) (enactCountyEqualizationCode x).words ∧
    consequence ⟨enactCountyEqualizationCode x,some true,.enactCountyEqualization x⟩ = .effect (.enactCountyEqualization (decidePlan (enactCountyEqualizationPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactCountyMarketCode : EnactCountyMarketInput → Code
  | .readCA_401_13 .. => .readCA_401_13

theorem enactCountyMarket_every_paragraph (x : EnactCountyMarketInput) :
    coveredRows (enactCountyMarketPlan x) (enactCountyMarketCode x).words ∧
    consequence ⟨enactCountyMarketCode x,some true,.enactCountyMarket x⟩ = .effect (.enactCountyMarket (decidePlan (enactCountyMarketPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactDataSharingCode : EnactDataSharingInput → Code
  | .readCA_19544 .. => .readCA_19544
  | .readCA_19546_5 .. => .readCA_19546_5
  | .readCA_19552 .. => .readCA_19552
  | .readCA_19560_5 .. => .readCA_19560_5
  | .readCA_19567 .. => .readCA_19567

theorem enactDataSharing_every_paragraph (x : EnactDataSharingInput) :
    coveredRows (enactDataSharingPlan x) (enactDataSharingCode x).words ∧
    consequence ⟨enactDataSharingCode x,some true,.enactDataSharing x⟩ = .effect (.enactDataSharing (decidePlan (enactDataSharingPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactDefaultSaleCode : EnactDefaultSaleInput → Code
  | .readCA_3366 .. => .readCA_3366
  | .readCA_3691_4 .. => .readCA_3691_4
  | .readCA_3691_5 .. => .readCA_3691_5
  | .readCA_3691_6 .. => .readCA_3691_6
  | .readCA_3695_3 .. => .readCA_3695_3
  | .readCA_3704_5 .. => .readCA_3704_5
  | .readCA_3709 .. => .readCA_3709
  | .readCA_3722 .. => .readCA_3722
  | .readCA_3774 .. => .readCA_3774
  | .readCA_3796 .. => .readCA_3796
  | .readCA_3801 .. => .readCA_3801
  | .readCA_3803 .. => .readCA_3803
  | .readCA_3806 .. => .readCA_3806
  | .readCA_3963 .. => .readCA_3963
  | .readCA_3970 .. => .readCA_3970
  | .readCA_3436 .. => .readCA_3436

theorem enactDefaultSale_every_paragraph (x : EnactDefaultSaleInput) :
    coveredRows (enactDefaultSalePlan x) (enactDefaultSaleCode x).words ∧
    consequence ⟨enactDefaultSaleCode x,some true,.enactDefaultSale x⟩ = .effect (.enactDefaultSale (decidePlan (enactDefaultSalePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactDisasterCode : EnactDisasterInput → Code
  | .readCA_17158_5 .. => .readCA_17158_5

theorem enactDisaster_every_paragraph (x : EnactDisasterInput) :
    coveredRows (enactDisasterPlan x) (enactDisasterCode x).words ∧
    consequence ⟨enactDisasterCode x,some true,.enactDisaster x⟩ = .effect (.enactDisaster (decidePlan (enactDisasterPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactDispositionCode : EnactDispositionInput → Code
  | .readCA_18036_5 .. => .readCA_18036_5
  | .readCA_24902 .. => .readCA_24902
  | .readCA_24912 .. => .readCA_24912
  | .readCA_24913 .. => .readCA_24913
  | .readCA_24916_2 .. => .readCA_24916_2
  | .readCA_24917 .. => .readCA_24917
  | .readCA_24919 .. => .readCA_24919
  | .readCA_24946 .. => .readCA_24946
  | .readCA_24954 .. => .readCA_24954
  | .readCA_24963 .. => .readCA_24963
  | .readCA_24964 .. => .readCA_24964
  | .readCA_24965 .. => .readCA_24965
  | .readCA_24990_2 .. => .readCA_24990_2
  | .readCA_24990_8 .. => .readCA_24990_8
  | .readCA_24990_9 .. => .readCA_24990_9
  | .readCA_24991 .. => .readCA_24991
  | .readCA_24995 .. => .readCA_24995
  | .readCA_24998 .. => .readCA_24998
  | .readUS_1013 .. => .readUS_1013
  | .readUS_1019 .. => .readUS_1019
  | .readUS_1021 .. => .readUS_1021
  | .readUS_1053 .. => .readUS_1053
  | .readUS_1054 .. => .readUS_1054

theorem enactDisposition_every_paragraph (x : EnactDispositionInput) :
    coveredRows (enactDispositionPlan x) (enactDispositionCode x).words ∧
    consequence ⟨enactDispositionCode x,some true,.enactDisposition x⟩ = .effect (.enactDisposition (decidePlan (enactDispositionPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactDisputesCode : EnactDisputesInput → Code
  | .readUS_6806 .. => .readUS_6806
  | .readUS_6807 .. => .readUS_6807
  | .readUS_6872 .. => .readUS_6872
  | .readUS_7102 .. => .readUS_7102

theorem enactDisputes_every_paragraph (x : EnactDisputesInput) :
    coveredRows (enactDisputesPlan x) (enactDisputesCode x).words ∧
    consequence ⟨enactDisputesCode x,some true,.enactDisputes x⟩ = .effect (.enactDisputes (decidePlan (enactDisputesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .readCA_17001 => interpretationOf library enactConformCode enactConformPlan
      .enactConform .enactConform enactConform_every_paragraph (.readCA_17001 (10))
  | .readCA_17003 => interpretationOf library enactConformCode enactConformPlan
      .enactConform .enactConform enactConform_every_paragraph (.readCA_17003 ("Franchise Tax Board"))
  | .readCA_17004 => interpretationOf library enactConformCode enactConformPlan
      .enactConform .enactConform enactConform_every_paragraph (.readCA_17004 ((.natural, true)))
  | .readCA_17006 => interpretationOf library enactConformCode enactConformPlan
      .enactConform .enactConform enactConform_every_paragraph (.readCA_17006 ((.guardian, true)))
  | .readCA_17012 => interpretationOf library enactConformCode enactConformPlan
      .enactConform .enactConform enactConform_every_paragraph (.readCA_17012 ((.accrual, ((.some ⟨2025, 5, 15⟩), ((.some ⟨2025, 5, 15⟩), (.some ⟨2025, 5, 15⟩))))))
  | .readCA_17020_11 => interpretationOf library enactConformCode enactConformPlan
      .enactConform .enactConform enactConform_every_paragraph (.readCA_17020_11 (⟨true, 10000, 10000, 18000, 7500, true, true, false, true, true⟩))
  | .readCA_17020_1 => interpretationOf library enactConformCode enactConformPlan
      .enactConform .enactConform enactConform_every_paragraph (.readCA_17020_1 (⟨.part10, true, false, true, true⟩))
  | .readCA_17020_2 => interpretationOf library enactConformCode enactConformPlan
      .enactConform .enactConform enactConform_every_paragraph (.readCA_17020_2 (⟨.part10, true, false, true, true⟩))
  | .readCA_17020_3 => interpretationOf library enactConformCode enactConformPlan
      .enactConform .enactConform enactConform_every_paragraph (.readCA_17020_3 (⟨.part10, true, false, true, true⟩))
  | .readCA_17020_4 => interpretationOf library enactConformCode enactConformPlan
      .enactConform .enactConform enactConform_every_paragraph (.readCA_17020_4 (⟨.part10, true, false, true, true⟩))
  | .readCA_17020_9 => interpretationOf library enactConformCode enactConformPlan
      .enactConform .enactConform enactConform_every_paragraph (.readCA_17020_9 (⟨true, true, 100, 365, 2023, 2025⟩))
  | .readCA_17020 => interpretationOf library enactConformCode enactConformPlan
      .enactConform .enactConform enactConform_every_paragraph (.readCA_17020 (true))
  | .readCA_17021 => interpretationOf library enactConformCode enactConformPlan
      .enactConform .enactConform enactConform_every_paragraph (.readCA_17021 ((true, true)))
  | .readCA_17022 => interpretationOf library enactConformCode enactConformPlan
      .enactConform .enactConform enactConform_every_paragraph (.readCA_17022 ((true, (true, true))))
  | .readCA_17023 => interpretationOf library enactConformCode enactConformPlan
      .enactConform .enactConform enactConform_every_paragraph (.readCA_17023 ((true, (true, (true, true)))))
  | .readCA_17024 => interpretationOf library enactConformCode enactConformPlan
      .enactConform .enactConform enactConform_every_paragraph (.readCA_17024 (⟨2025, 5, 15⟩))
  | .readCA_17029 => interpretationOf library enactConformCode enactConformPlan
      .enactConform .enactConform enactConform_every_paragraph (.readCA_17029 ((.right, (⟨1980, 7, 8⟩, ⟨2026, 12, 31⟩))))
  | .readCA_17032 => interpretationOf library enactConformCode enactConformPlan
      .enactConform .enactConform enactConform_every_paragraph (.readCA_17032 (("sample", "sample")))
  | .readCA_17035 => interpretationOf library enactConformCode enactConformPlan
      .enactConform .enactConform enactConform_every_paragraph (.readCA_17035 (true))
  | .readCA_17036 => interpretationOf library enactConformCode enactConformPlan
      .enactConform .enactConform enactConform_every_paragraph (.readCA_17036 ((false, (true, true))))
  | .readCA_17039_1 => interpretationOf library enactConformCode enactConformPlan
      .enactConform .enactConform enactConform_every_paragraph (.readCA_17039_1 ((true, (125, (125, 125)))))
  | .readCA_23001 => interpretationOf library enactConformCode enactConformPlan
      .enactConform .enactConform enactConform_every_paragraph (.readCA_23001 (11))
  | .readCA_23002 => interpretationOf library enactConformCode enactConformPlan
      .enactConform .enactConform enactConform_every_paragraph (.readCA_23002 ((.franchisePredecessor, false)))
  | .readCA_23004 => interpretationOf library enactConformCode enactConformPlan
      .enactConform .enactConform enactConform_every_paragraph (.readCA_23004 ((true, "sample")))
  | .readCA_23033 => interpretationOf library enactConformCode enactConformPlan
      .enactConform .enactConform enactConform_every_paragraph (.readCA_23033 ((.accrual, ((.some ⟨2025, 5, 15⟩), ((.some ⟨2025, 5, 15⟩), (.some ⟨2025, 5, 15⟩))))))
  | .readCA_23035 => interpretationOf library enactConformCode enactConformPlan
      .enactConform .enactConform enactConform_every_paragraph (.readCA_23035 ((true, (true, (true, true)))))
  | .readCA_23036_1 => interpretationOf library enactConformCode enactConformPlan
      .enactConform .enactConform enactConform_every_paragraph (.readCA_23036_1 ((true, (125, (125, 125)))))
  | .readCA_23037 => interpretationOf library enactConformCode enactConformPlan
      .enactConform .enactConform enactConform_every_paragraph (.readCA_23037 ((.ch2, true)))
  | .readCA_23039 => interpretationOf library enactConformFromCA_23039Code enactConformFromCA_23039Plan
      .enactConformFromCA_23039 .enactConformFromCA_23039 enactConformFromCA_23039_every_paragraph (.readCA_23039 ((true, (true, true))))
  | .readCA_23040 => interpretationOf library enactConformFromCA_23039Code enactConformFromCA_23039Plan
      .enactConformFromCA_23039 .enactConformFromCA_23039 enactConformFromCA_23039_every_paragraph (.readCA_23040 (⟨true, true, true, (.partner ⟨125, 125, 125, 125, 125, 82000⟩ (.listed .stockOrConvertible) true true)⟩))
  | .readCA_23043_5 => interpretationOf library enactConformFromCA_23039Code enactConformFromCA_23039Plan
      .enactConformFromCA_23039 .enactConformFromCA_23039 enactConformFromCA_23039_every_paragraph (.readCA_23043_5 ((true, (125, 125))))
  | .readCA_23044 => interpretationOf library enactConformFromCA_23039Code enactConformFromCA_23039Plan
      .enactConformFromCA_23039 .enactConformFromCA_23039 enactConformFromCA_23039_every_paragraph (.readCA_23044 (((.commercial true true), (true, true))))
  | .readCA_23045_1 => interpretationOf library enactConformFromCA_23039Code enactConformFromCA_23039Plan
      .enactConformFromCA_23039 .enactConformFromCA_23039 enactConformFromCA_23039_every_paragraph (.readCA_23045_1 (⟨.part11, true, true, false, true⟩))
  | .readCA_23045_2 => interpretationOf library enactConformFromCA_23039Code enactConformFromCA_23039Plan
      .enactConformFromCA_23039 .enactConformFromCA_23039 enactConformFromCA_23039_every_paragraph (.readCA_23045_2 (⟨.part11, true, true, false, true⟩))
  | .readCA_23045_3 => interpretationOf library enactConformFromCA_23039Code enactConformFromCA_23039Plan
      .enactConformFromCA_23039 .enactConformFromCA_23039 enactConformFromCA_23039_every_paragraph (.readCA_23045_3 (⟨.part11, true, true, false, true⟩))
  | .readCA_23045_4 => interpretationOf library enactConformFromCA_23039Code enactConformFromCA_23039Plan
      .enactConformFromCA_23039 .enactConformFromCA_23039 enactConformFromCA_23039_every_paragraph (.readCA_23045_4 (⟨.part11, true, true, false, true⟩))
  | .readCA_23045_5 => interpretationOf library enactConformFromCA_23039Code enactConformFromCA_23039Plan
      .enactConformFromCA_23039 .enactConformFromCA_23039 enactConformFromCA_23039_every_paragraph (.readCA_23045_5 (⟨true, true, 100, 365, 2023, 2025⟩))
  | .readCA_23048 => interpretationOf library enactConformFromCA_23039Code enactConformFromCA_23039Plan
      .enactConformFromCA_23039 .enactConformFromCA_23039 enactConformFromCA_23039_every_paragraph (.readCA_23048 (⟨false, true, 1940, 2024, 2025, true, false⟩))
  | .readCA_23050 => interpretationOf library enactConformFromCA_23039Code enactConformFromCA_23039Plan
      .enactConformFromCA_23039 .enactConformFromCA_23039 enactConformFromCA_23039_every_paragraph (.readCA_23050 ((false, .ch1_5)))
  | .readCA_23051 => interpretationOf library enactConformFromCA_23039Code enactConformFromCA_23039Plan
      .enactConformFromCA_23039 .enactConformFromCA_23039 enactConformFromCA_23039_every_paragraph (.readCA_23051 (⟨2025, 5, 15⟩))
  | .readCA_23053 => interpretationOf library enactConformFromCA_23039Code enactConformFromCA_23039Plan
      .enactConformFromCA_23039 .enactConformFromCA_23039 enactConformFromCA_23039_every_paragraph (.readCA_23053 ((.right, (⟨1980, 7, 8⟩, ⟨2026, 12, 31⟩))))
  | .readCA_23056 => interpretationOf library enactConformFromCA_23039Code enactConformFromCA_23039Plan
      .enactConformFromCA_23039 .enactConformFromCA_23039 enactConformFromCA_23039_every_paragraph (.readCA_23056 (("sample", "sample")))
  | .readCA_23059 => interpretationOf library enactConformFromCA_23039Code enactConformFromCA_23039Plan
      .enactConformFromCA_23039 .enactConformFromCA_23039 enactConformFromCA_23039_every_paragraph (.readCA_23059 ((false, (true, true))))
  | .readCA_20800 => interpretationOf library enactCountyDeferralCode enactCountyDeferralPlan
      .enactCountyDeferral .enactCountyDeferral enactCountyDeferral_every_paragraph (.readCA_20800 (true))
  | .readCA_20805 => interpretationOf library enactCountyDeferralCode enactCountyDeferralPlan
      .enactCountyDeferral .enactCountyDeferral enactCountyDeferral_every_paragraph (.readCA_20805 (true))
  | .readCA_20806 => interpretationOf library enactCountyDeferralCode enactCountyDeferralPlan
      .enactCountyDeferral .enactCountyDeferral enactCountyDeferral_every_paragraph (.readCA_20806 (true))
  | .readCA_1641 => interpretationOf library enactCountyEqualizationCode enactCountyEqualizationPlan
      .enactCountyEqualization .enactCountyEqualization enactCountyEqualization_every_paragraph (.readCA_1641 (⟨true, true, .binding, 125, true, true, none, true, 125, none, none, none⟩))
  | .readCA_1716 => interpretationOf library enactCountyEqualizationCode enactCountyEqualizationPlan
      .enactCountyEqualization .enactCountyEqualization enactCountyEqualization_every_paragraph ((let (x1,x2) : Bool × Bool := (true, true); .readCA_1716 x1 x2))
  | .readCA_1753 => interpretationOf library enactCountyEqualizationCode enactCountyEqualizationPlan
      .enactCountyEqualization .enactCountyEqualization enactCountyEqualization_every_paragraph (.readCA_1753 ((.cons 125 [])))
  | .readCA_1756 => interpretationOf library enactCountyEqualizationCode enactCountyEqualizationPlan
      .enactCountyEqualization .enactCountyEqualization enactCountyEqualization_every_paragraph (.readCA_1756 (125))
  | .readCA_2050 => interpretationOf library enactCountyEqualizationCode enactCountyEqualizationPlan
      .enactCountyEqualization .enactCountyEqualization enactCountyEqualization_every_paragraph (.readCA_2050 ((true, { fiscalStart := 2025, asOf := { year := 2025, month := 12, day := 3 }, debtLimit2052 := true, aug20Total := 800000000, lastStateNotice := some { year := 2025, month := 11, day := 20 }, correctedAllAtNotice := 820000000, finalLocalAdjournment := some { year := 2025, month := 11, day := 30 }, correctedAllAfterAdjournment := 815000000, lastEventsAndTotalsConfirmed := true })))
  | .readCA_2052 => interpretationOf library enactCountyEqualizationCode enactCountyEqualizationPlan
      .enactCountyEqualization .enactCountyEqualization enactCountyEqualization_every_paragraph (.readCA_2052 ({ fiscalStart := 2025, asOf := { year := 2025, month := 12, day := 3 }, debtLimit2052 := true, aug20Total := 800000000, lastStateNotice := some { year := 2025, month := 11, day := 20 }, correctedAllAtNotice := 820000000, finalLocalAdjournment := some { year := 2025, month := 11, day := 30 }, correctedAllAfterAdjournment := 815000000, lastEventsAndTotalsConfirmed := true }))
  | .readCA_2053 => interpretationOf library enactCountyEqualizationCode enactCountyEqualizationPlan
      .enactCountyEqualization .enactCountyEqualization enactCountyEqualization_every_paragraph (.readCA_2053 ({ fiscalStart := 2025, asOf := { year := 2025, month := 12, day := 3 }, debtLimit2052 := true, aug20Total := 800000000, lastStateNotice := some { year := 2025, month := 11, day := 20 }, correctedAllAtNotice := 820000000, finalLocalAdjournment := some { year := 2025, month := 11, day := 30 }, correctedAllAfterAdjournment := 815000000, lastEventsAndTotalsConfirmed := true }))
  | .readCA_2055 => interpretationOf library enactCountyEqualizationCode enactCountyEqualizationPlan
      .enactCountyEqualization .enactCountyEqualization enactCountyEqualization_every_paragraph (.readCA_2055 ({ fiscalStart := 2025, asOf := { year := 2025, month := 12, day := 3 }, debtLimit2052 := true, aug20Total := 800000000, lastStateNotice := some { year := 2025, month := 11, day := 20 }, correctedAllAtNotice := 820000000, finalLocalAdjournment := some { year := 2025, month := 11, day := 30 }, correctedAllAfterAdjournment := 815000000, lastEventsAndTotalsConfirmed := true }))
  | .readCA_401_13 => interpretationOf library enactCountyMarketCode enactCountyMarketPlan
      .enactCountyMarket .enactCountyMarket enactCountyMarket_every_paragraph (.readCA_401_13 ((125, (.cons (125, 125) []))))
  | .readCA_19544 => interpretationOf library enactDataSharingCode enactDataSharingPlan
      .enactDataSharing .enactDataSharing enactDataSharing_every_paragraph ((let (x1,x2) : Bool × Bool := (true, true); .readCA_19544 x1 x2))
  | .readCA_19546_5 => interpretationOf library enactDataSharingCode enactDataSharingPlan
      .enactDataSharing .enactDataSharing enactDataSharing_every_paragraph ((let (x1,x2,x3) : Bool × Bool × Bool := (true, (true, true)); .readCA_19546_5 x1 x2 x3))
  | .readCA_19552 => interpretationOf library enactDataSharingCode enactDataSharingPlan
      .enactDataSharing .enactDataSharing enactDataSharing_every_paragraph ((let (x1,x2) : Bool × Bool := (false, false); .readCA_19552 x1 x2))
  | .readCA_19560_5 => interpretationOf library enactDataSharingCode enactDataSharingPlan
      .enactDataSharing .enactDataSharing enactDataSharing_every_paragraph ((let (x1,x2) : Bool × Bool := (true, true); .readCA_19560_5 x1 x2))
  | .readCA_19567 => interpretationOf library enactDataSharingCode enactDataSharingPlan
      .enactDataSharing .enactDataSharing enactDataSharing_every_paragraph ((let (x1,x2) : Bool × Bool := (true, true); .readCA_19567 x1 x2))
  | .readCA_3366 => interpretationOf library enactDefaultSaleCode enactDefaultSalePlan
      .enactDefaultSale .enactDefaultSale enactDefaultSale_every_paragraph (.readCA_3366 (true))
  | .readCA_3691_4 => interpretationOf library enactDefaultSaleCode enactDefaultSalePlan
      .enactDefaultSale .enactDefaultSale enactDefaultSale_every_paragraph (.readCA_3691_4 (true))
  | .readCA_3691_5 => interpretationOf library enactDefaultSaleCode enactDefaultSalePlan
      .enactDefaultSale .enactDefaultSale enactDefaultSale_every_paragraph (.readCA_3691_5 (true))
  | .readCA_3691_6 => interpretationOf library enactDefaultSaleCode enactDefaultSalePlan
      .enactDefaultSale .enactDefaultSale enactDefaultSale_every_paragraph ((let (x1,x2) : Bool × List String := (true, (.cons "sample" [])); .readCA_3691_6 x1 x2))
  | .readCA_3695_3 => interpretationOf library enactDefaultSaleCode enactDefaultSalePlan
      .enactDefaultSale .enactDefaultSale enactDefaultSale_every_paragraph (.readCA_3695_3 (true))
  | .readCA_3704_5 => interpretationOf library enactDefaultSaleCode enactDefaultSalePlan
      .enactDefaultSale .enactDefaultSale enactDefaultSale_every_paragraph (.readCA_3704_5 (true))
  | .readCA_3709 => interpretationOf library enactDefaultSaleCode enactDefaultSalePlan
      .enactDefaultSale .enactDefaultSale enactDefaultSale_every_paragraph (.readCA_3709 (true))
  | .readCA_3722 => interpretationOf library enactDefaultSaleCode enactDefaultSalePlan
      .enactDefaultSale .enactDefaultSale enactDefaultSale_every_paragraph ((let (x1,x2) : Bool × List Nat := (true, (.cons 125 [])); .readCA_3722 x1 x2))
  | .readCA_3774 => interpretationOf library enactDefaultSaleCode enactDefaultSalePlan
      .enactDefaultSale .enactDefaultSale enactDefaultSale_every_paragraph (.readCA_3774 (true))
  | .readCA_3796 => interpretationOf library enactDefaultSaleCode enactDefaultSalePlan
      .enactDefaultSale .enactDefaultSale enactDefaultSale_every_paragraph (.readCA_3796 (true))
  | .readCA_3801 => interpretationOf library enactDefaultSaleCode enactDefaultSalePlan
      .enactDefaultSale .enactDefaultSale enactDefaultSale_every_paragraph (.readCA_3801 (true))
  | .readCA_3803 => interpretationOf library enactDefaultSaleCode enactDefaultSalePlan
      .enactDefaultSale .enactDefaultSale enactDefaultSale_every_paragraph (.readCA_3803 (⟨⟨⟨2025, 5, 15⟩, true, true, true, 125, 125, 125⟩, true, ⟨2025, 5, 15⟩, false, ⟨2025, 5, 15⟩, ⟨⟨2025, 5, 15⟩, 125⟩, none, true, true⟩))
  | .readCA_3806 => interpretationOf library enactDefaultSaleCode enactDefaultSalePlan
      .enactDefaultSale .enactDefaultSale enactDefaultSale_every_paragraph ((let (x1,x2) : Bool × TaxLaw.DefaultSale.Burden := (true, .laterSecuredInstallment); .readCA_3806 x1 x2))
  | .readCA_3963 => interpretationOf library enactDefaultSaleCode enactDefaultSalePlan
      .enactDefaultSale .enactDefaultSale enactDefaultSale_every_paragraph (.readCA_3963 (true))
  | .readCA_3970 => interpretationOf library enactDefaultSaleCode enactDefaultSalePlan
      .enactDefaultSale .enactDefaultSale enactDefaultSale_every_paragraph (.readCA_3970 (true))
  | .readCA_3436 => interpretationOf library enactDefaultSaleCode enactDefaultSalePlan
      .enactDefaultSale .enactDefaultSale enactDefaultSale_every_paragraph ((let (x1,x2,x3,x4,x5) : Nat × Bool × Bool × Bool × Bool := (125, (true, (true, (true, true)))); .readCA_3436 x1 x2 x3 x4 x5))
  | .readCA_17158_5 => interpretationOf library enactDisasterCode enactDisasterPlan
      .enactDisaster .enactDisaster enactDisaster_every_paragraph (.readCA_17158_5 (.publicLaw118_148))
  | .readCA_18036_5 => interpretationOf library enactDispositionCode enactDispositionPlan
      .enactDisposition .enactDisposition enactDisposition_every_paragraph (.readCA_18036_5 ((125, 125)))
  | .readCA_24902 => interpretationOf library enactDispositionCode enactDispositionPlan
      .enactDisposition .enactDisposition enactDisposition_every_paragraph (.readCA_24902 (⟨125, 125, 125, 125, ⟨125, 125⟩, false, ⟨125, 125⟩, false, false⟩))
  | .readCA_24912 => interpretationOf library enactDispositionCode enactDispositionPlan
      .enactDisposition .enactDisposition enactDisposition_every_paragraph (.readCA_24912 (⟨125, 125, none⟩))
  | .readCA_24913 => interpretationOf library enactDispositionCode enactDispositionPlan
      .enactDisposition .enactDisposition enactDisposition_every_paragraph (.readCA_24913 ((true, 125)))
  | .readCA_24916_2 => interpretationOf library enactDispositionCode enactDispositionPlan
      .enactDisposition .enactDisposition enactDisposition_every_paragraph (.readCA_24916_2 (51061))
  | .readCA_24917 => interpretationOf library enactDispositionCode enactDispositionPlan
      .enactDisposition .enactDisposition enactDisposition_every_paragraph (.readCA_24917 (((.cons 125 []), 125)))
  | .readCA_24919 => interpretationOf library enactDispositionCode enactDispositionPlan
      .enactDisposition .enactDisposition enactDisposition_every_paragraph (.readCA_24919 ((125, 125)))
  | .readCA_24946 => interpretationOf library enactDispositionCode enactDispositionPlan
      .enactDisposition .enactDisposition enactDisposition_every_paragraph (.readCA_24946 ((.earlierYear true true ⟨2025, 5, 15⟩)))
  | .readCA_24954 => interpretationOf library enactDispositionCode enactDispositionPlan
      .enactDisposition .enactDisposition enactDisposition_every_paragraph (.readCA_24954 ((.later (.deemedSale true) 125 125)))
  | .readCA_24963 => interpretationOf library enactDispositionCode enactDispositionPlan
      .enactDisposition .enactDisposition enactDisposition_every_paragraph (.readCA_24963 ((125, (125, 125))))
  | .readCA_24964 => interpretationOf library enactDispositionCode enactDispositionPlan
      .enactDisposition .enactDisposition enactDisposition_every_paragraph (.readCA_24964 ((20251231, (true, 20251231))))
  | .readCA_24965 => interpretationOf library enactDispositionCode enactDispositionPlan
      .enactDisposition .enactDisposition enactDisposition_every_paragraph (.readCA_24965 ((true, (125, 125))))
  | .readCA_24990_2 => interpretationOf library enactDispositionCode enactDispositionPlan
      .enactDisposition .enactDisposition enactDisposition_every_paragraph (.readCA_24990_2 (.preferred301DivisionA))
  | .readCA_24990_8 => interpretationOf library enactDispositionCode enactDispositionPlan
      .enactDisposition .enactDisposition enactDisposition_every_paragraph (.readCA_24990_8 ((125, 125)))
  | .readCA_24990_9 => interpretationOf library enactDispositionCode enactDispositionPlan
      .enactDisposition .enactDisposition enactDisposition_every_paragraph (.readCA_24990_9 (.patent13314in1221or1231))
  | .readCA_24991 => interpretationOf library enactDispositionCode enactDispositionPlan
      .enactDisposition .enactDisposition enactDisposition_every_paragraph (.readCA_24991 (true))
  | .readCA_24995 => interpretationOf library enactDispositionCode enactDispositionPlan
      .enactDisposition .enactDisposition enactDisposition_every_paragraph (.readCA_24995 (.partVIofP))
  | .readCA_24998 => interpretationOf library enactDispositionCode enactDispositionPlan
      .enactDisposition .enactDisposition enactDisposition_every_paragraph (.readCA_24998 ((.wash ⟨⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, (.longLoss true), true, true, 125, 125, 125, 125, true⟩)))
  | .readUS_1013 => interpretationOf library enactDispositionCode enactDispositionPlan
      .enactDisposition .enactDisposition enactDisposition_every_paragraph (.readUS_1013 ((true, 125)))
  | .readUS_1019 => interpretationOf library enactDispositionCode enactDispositionPlan
      .enactDisposition .enactDisposition enactDisposition_every_paragraph (.readUS_1019 ((true, 125)))
  | .readUS_1021 => interpretationOf library enactDispositionCode enactDispositionPlan
      .enactDisposition .enactDisposition enactDisposition_every_paragraph (.readUS_1021 (125))
  | .readUS_1053 => interpretationOf library enactDispositionCode enactDispositionPlan
      .enactDisposition .enactDisposition enactDisposition_every_paragraph (.readUS_1053 ((125, (125, 125))))
  | .readUS_1054 => interpretationOf library enactDispositionCode enactDispositionPlan
      .enactDisposition .enactDisposition enactDisposition_every_paragraph (.readUS_1054 ((true, (125, 125))))
  | .readUS_6806 => interpretationOf library enactDisputesCode enactDisputesPlan
      .enactDisputes .enactDisputes enactDisputes_every_paragraph ((let (x1,x2) : Bool × Bool := (true, false); .readUS_6806 x1 x2))
  | .readUS_6807 => interpretationOf library enactDisputesCode enactDisputesPlan
      .enactDisputes .enactDisputes enactDisputes_every_paragraph ((let (x1,x2,x3) : Bool × Bool × Bool := (true, (true, false)); .readUS_6807 x1 x2 x3))
  | .readUS_6872 => interpretationOf library enactDisputesCode enactDisputesPlan
      .enactDisputes .enactDisputes enactDisputes_every_paragraph (.readUS_6872 ((true, (⟨2025, 5, 15⟩, none))))
  | .readUS_7102 => interpretationOf library enactDisputesCode enactDisputesPlan
      .enactDisputes .enactDisputes enactDisputes_every_paragraph (.readUS_7102 ((.cons true [])))

def catalog : List Code := [
  .readCA_17001, .readCA_17003, .readCA_17004, .readCA_17006, .readCA_17012,
  .readCA_17020_11, .readCA_17020_1, .readCA_17020_2, .readCA_17020_3, .readCA_17020_4,
  .readCA_17020_9, .readCA_17020, .readCA_17021, .readCA_17022, .readCA_17023,
  .readCA_17024, .readCA_17029, .readCA_17032, .readCA_17035, .readCA_17036,
  .readCA_17039_1, .readCA_23001, .readCA_23002, .readCA_23004, .readCA_23033,
  .readCA_23035, .readCA_23036_1, .readCA_23037, .readCA_23039, .readCA_23040,
  .readCA_23043_5, .readCA_23044, .readCA_23045_1, .readCA_23045_2, .readCA_23045_3,
  .readCA_23045_4, .readCA_23045_5, .readCA_23048, .readCA_23050, .readCA_23051,
  .readCA_23053, .readCA_23056, .readCA_23059, .readCA_20800, .readCA_20805,
  .readCA_20806, .readCA_1641, .readCA_1716, .readCA_1753, .readCA_1756,
  .readCA_2050, .readCA_2052, .readCA_2053, .readCA_2055, .readCA_401_13,
  .readCA_19544, .readCA_19546_5, .readCA_19552, .readCA_19560_5, .readCA_19567,
  .readCA_3366, .readCA_3691_4, .readCA_3691_5, .readCA_3691_6, .readCA_3695_3,
  .readCA_3704_5, .readCA_3709, .readCA_3722, .readCA_3774, .readCA_3796,
  .readCA_3801, .readCA_3803, .readCA_3806, .readCA_3963, .readCA_3970,
  .readCA_3436, .readCA_17158_5, .readCA_18036_5, .readCA_24902, .readCA_24912,
  .readCA_24913, .readCA_24916_2, .readCA_24917, .readCA_24919, .readCA_24946,
  .readCA_24954, .readCA_24963, .readCA_24964, .readCA_24965, .readCA_24990_2,
  .readCA_24990_8, .readCA_24990_9, .readCA_24991, .readCA_24995, .readCA_24998,
  .readUS_1013, .readUS_1019, .readUS_1021, .readUS_1053, .readUS_1054,
  .readUS_6806, .readUS_6807, .readUS_6872, .readUS_7102]
end TaxLaw.SectionDecisionsEnactConformLaw
