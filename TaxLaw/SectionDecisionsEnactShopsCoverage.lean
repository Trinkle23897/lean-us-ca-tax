import TaxLaw.SectionDecisionsEnactShopsRules
namespace TaxLaw.SectionDecisionsEnactShopsLaw
open Lean
open TaxLaw.SectionDecisionsLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def enactShopsCode : EnactShopsInput → Code
  | .readCA_6001 .. => .readCA_6001
  | .readCA_6003 .. => .readCA_6003
  | .readCA_6004 .. => .readCA_6004
  | .readCA_6005 .. => .readCA_6005
  | .readCA_6006_6 .. => .readCA_6006_6
  | .readCA_6009_RTC6009_19652 .. => .readCA_6009_RTC6009_19652
  | .readCA_6010_11 .. => .readCA_6010_11
  | .readCA_6010_40 .. => .readCA_6010_40
  | .readCA_6010_4 .. => .readCA_6010_4
  | .readCA_6010_7 .. => .readCA_6010_7
  | .readCA_6013 .. => .readCA_6013
  | .readCA_6016_3 .. => .readCA_6016_3
  | .readCA_6016_5 .. => .readCA_6016_5
  | .readCA_6016_RTC6016_194136 .. => .readCA_6016_RTC6016_194136
  | .readCA_6018_4 .. => .readCA_6018_4
  | .readCA_6018_5 .. => .readCA_6018_5
  | .readCA_6018_7 .. => .readCA_6018_7
  | .readCA_6018_8 .. => .readCA_6018_8
  | .readCA_6019 .. => .readCA_6019
  | .readCA_6020 .. => .readCA_6020
  | .readCA_6025 .. => .readCA_6025
  | .readCA_6028 .. => .readCA_6028
  | .readCA_6030 .. => .readCA_6030
  | .readCA_6040 .. => .readCA_6040
  | .readCA_6043_1 .. => .readCA_6043_1
  | .readCA_6045 .. => .readCA_6045
  | .readCA_6263 .. => .readCA_6263
  | .readCA_6384 .. => .readCA_6384

theorem enactShops_every_paragraph (x : EnactShopsInput) :
    coveredRows (enactShopsPlan x) (enactShopsCode x).words ∧
    consequence ⟨enactShopsCode x,some true,.enactShops x⟩ = .effect (.enactShops (decidePlan (enactShopsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactShopsFromCA_6386Code : EnactShopsFromCA_6386Input → Code
  | .readCA_6386 .. => .readCA_6386
  | .readCA_6387 .. => .readCA_6387
  | .readCA_6405 .. => .readCA_6405
  | .readCA_6410 .. => .readCA_6410
  | .readCA_6422_1 .. => .readCA_6422_1

theorem enactShopsFromCA_6386_every_paragraph (x : EnactShopsFromCA_6386Input) :
    coveredRows (enactShopsFromCA_6386Plan x) (enactShopsFromCA_6386Code x).words ∧
    consequence ⟨enactShopsFromCA_6386Code x,some true,.enactShopsFromCA_6386 x⟩ = .effect (.enactShopsFromCA_6386 (decidePlan (enactShopsFromCA_6386Plan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactSmallFirmCode : EnactSmallFirmInput → Code
  | .readCA_23561 .. => .readCA_23561
  | .readCA_23804 .. => .readCA_23804
  | .readCA_23807 .. => .readCA_23807
  | .readCA_24612 .. => .readCA_24612

theorem enactSmallFirm_every_paragraph (x : EnactSmallFirmInput) :
    coveredRows (enactSmallFirmPlan x) (enactSmallFirmCode x).words ∧
    consequence ⟨enactSmallFirmCode x,some true,.enactSmallFirm x⟩ = .effect (.enactSmallFirm (decidePlan (enactSmallFirmPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactSourcedCode : EnactSourcedInput → Code
  | .readCA_17301_4 .. => .readCA_17301_4
  | .readCA_17301_5 .. => .readCA_17301_5
  | .readCA_17301 .. => .readCA_17301
  | .readCA_17304 .. => .readCA_17304
  | .readCA_17306 .. => .readCA_17306

theorem enactSourced_every_paragraph (x : EnactSourcedInput) :
    coveredRows (enactSourcedPlan x) (enactSourcedCode x).words ∧
    consequence ⟨enactSourcedCode x,some true,.enactSourced x⟩ = .effect (.enactSourced (decidePlan (enactSourcedPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactSpecialAssetsCode : EnactSpecialAssetsInput → Code
  | .readCA_5301 .. => .readCA_5301
  | .readCA_5391 .. => .readCA_5391
  | .readCA_5392 .. => .readCA_5392
  | .readCA_5451 .. => .readCA_5451
  | .readCA_5452 .. => .readCA_5452
  | .readCA_5453 .. => .readCA_5453
  | .readCA_5456 .. => .readCA_5456
  | .readCA_5720_5 .. => .readCA_5720_5
  | .readCA_5720 .. => .readCA_5720
  | .readCA_5721 .. => .readCA_5721
  | .readCA_5761 .. => .readCA_5761
  | .readCA_5762 .. => .readCA_5762
  | .readCA_5763 .. => .readCA_5763
  | .readCA_5781 .. => .readCA_5781
  | .readCA_5782 .. => .readCA_5782
  | .readCA_5800 .. => .readCA_5800
  | .readCA_5811 .. => .readCA_5811
  | .readCA_5840 .. => .readCA_5840
  | .readCA_5900 .. => .readCA_5900
  | .readCA_5902 .. => .readCA_5902
  | .readCA_5903 .. => .readCA_5903
  | .readCA_5908 .. => .readCA_5908

theorem enactSpecialAssets_every_paragraph (x : EnactSpecialAssetsInput) :
    coveredRows (enactSpecialAssetsPlan x) (enactSpecialAssetsCode x).words ∧
    consequence ⟨enactSpecialAssetsCode x,some true,.enactSpecialAssets x⟩ = .effect (.enactSpecialAssets (decidePlan (enactSpecialAssetsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactSpecialExciseCode : EnactSpecialExciseInput → Code
  | .readUS_4219 .. => .readUS_4219
  | .readUS_4291 .. => .readUS_4291
  | .readUS_4293 .. => .readUS_4293
  | .readUS_4413 .. => .readUS_4413
  | .readUS_4073 .. => .readUS_4073
  | .readUS_4227 .. => .readUS_4227
  | .readUS_4405 .. => .readUS_4405
  | .readUS_4414 .. => .readUS_4414

theorem enactSpecialExcise_every_paragraph (x : EnactSpecialExciseInput) :
    coveredRows (enactSpecialExcisePlan x) (enactSpecialExciseCode x).words ∧
    consequence ⟨enactSpecialExciseCode x,some true,.enactSpecialExcise x⟩ = .effect (.enactSpecialExcise (decidePlan (enactSpecialExcisePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactStampedCode : EnactStampedInput → Code
  | .readCA_30001 .. => .readCA_30001
  | .readCA_30102_5 .. => .readCA_30102_5
  | .readCA_30103 .. => .readCA_30103
  | .readCA_30104 .. => .readCA_30104
  | .readCA_30105_5 .. => .readCA_30105_5
  | .readCA_30105 .. => .readCA_30105
  | .readCA_30106 .. => .readCA_30106
  | .readCA_30107 .. => .readCA_30107
  | .readCA_30131 .. => .readCA_30131
  | .readCA_30166_1 .. => .readCA_30166_1
  | .readCA_30448 .. => .readCA_30448
  | .readCA_30473 .. => .readCA_30473
  | .readCA_30480 .. => .readCA_30480

theorem enactStamped_every_paragraph (x : EnactStampedInput) :
    coveredRows (enactStampedPlan x) (enactStampedCode x).words ∧
    consequence ⟨enactStampedCode x,some true,.enactStamped x⟩ = .effect (.enactStamped (decidePlan (enactStampedPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactStateOwnerCode : EnactStateOwnerInput → Code
  | .readCA_17943 .. => .readCA_17943

theorem enactStateOwner_every_paragraph (x : EnactStateOwnerInput) :
    coveredRows (enactStateOwnerPlan x) (enactStateOwnerCode x).words ∧
    consequence ⟨enactStateOwnerCode x,some true,.enactStateOwner x⟩ = .effect (.enactStateOwner (decidePlan (enactStateOwnerPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactStateTradeCode : EnactStateTradeInput → Code
  | .readCA_31201 .. => .readCA_31201
  | .readCA_31203 .. => .readCA_31203
  | .readCA_32152 .. => .readCA_32152
  | .readCA_32203 .. => .readCA_32203
  | .readCA_32452_1 .. => .readCA_32452_1
  | .readCA_32552 .. => .readCA_32552

theorem enactStateTrade_every_paragraph (x : EnactStateTradeInput) :
    coveredRows (enactStateTradePlan x) (enactStateTradeCode x).words ∧
    consequence ⟨enactStateTradeCode x,some true,.enactStateTrade x⟩ = .effect (.enactStateTrade (decidePlan (enactStateTradePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactSuccessionCode : EnactSuccessionInput → Code
  | .readUS_2103 .. => .readUS_2103
  | .readUS_2205 .. => .readUS_2205
  | .readUS_2206 .. => .readUS_2206
  | .readUS_2207 .. => .readUS_2207

theorem enactSuccession_every_paragraph (x : EnactSuccessionInput) :
    coveredRows (enactSuccessionPlan x) (enactSuccessionCode x).words ∧
    consequence ⟨enactSuccessionCode x,some true,.enactSuccession x⟩ = .effect (.enactSuccession (decidePlan (enactSuccessionPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactSuppCode : EnactSuppInput → Code
  | .readCA_75_18 .. => .readCA_75_18
  | .readCA_75_2 .. => .readCA_75_2
  | .readCA_75_3 .. => .readCA_75_3
  | .readCA_75_42 .. => .readCA_75_42
  | .readCA_75_4 .. => .readCA_75_4
  | .readCA_75_50 .. => .readCA_75_50
  | .readCA_75_6 .. => .readCA_75_6
  | .readCA_75_80 .. => .readCA_75_80
  | .readCA_75_8 .. => .readCA_75_8
  | .readCA_75_9 .. => .readCA_75_9

theorem enactSupp_every_paragraph (x : EnactSuppInput) :
    coveredRows (enactSuppPlan x) (enactSuppCode x).words ∧
    consequence ⟨enactSuppCode x,some true,.enactSupp x⟩ = .effect (.enactSupp (decidePlan (enactSuppPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactTaxExemptCode : EnactTaxExemptInput → Code
  | .readCA_17677 .. => .readCA_17677
  | .readCA_23701y .. => .readCA_23701y
  | .readCA_23704_3 .. => .readCA_23704_3
  | .readCA_23706 .. => .readCA_23706
  | .readCA_23710 .. => .readCA_23710
  | .readUS_515 .. => .readUS_515
  | .readUS_526 .. => .readUS_526

theorem enactTaxExempt_every_paragraph (x : EnactTaxExemptInput) :
    coveredRows (enactTaxExemptPlan x) (enactTaxExemptCode x).words ∧
    consequence ⟨enactTaxExemptCode x,some true,.enactTaxExempt x⟩ = .effect (.enactTaxExempt (decidePlan (enactTaxExemptPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .readCA_6001 => interpretationOf library enactShopsCode enactShopsPlan
      .enactShops .enactShops enactShops_every_paragraph (.readCA_6001 (1))
  | .readCA_6003 => interpretationOf library enactShopsCode enactShopsPlan
      .enactShops .enactShops enactShops_every_paragraph (.readCA_6003 (2))
  | .readCA_6004 => interpretationOf library enactShopsCode enactShopsPlan
      .enactShops .enactShops enactShops_every_paragraph (.readCA_6004 (3))
  | .readCA_6005 => interpretationOf library enactShopsCode enactShopsPlan
      .enactShops .enactShops enactShops_every_paragraph (.readCA_6005 (.individual))
  | .readCA_6006_6 => interpretationOf library enactShopsCode enactShopsPlan
      .enactShops .enactShops enactShops_every_paragraph ((let (x1,x2,x3) : Bool × Bool × Nat := (true, (true, 125)); .readCA_6006_6 x1 x2 x3))
  | .readCA_6009_RTC6009_19652 => interpretationOf library enactShopsCode enactShopsPlan
      .enactShops .enactShops enactShops_every_paragraph (.readCA_6009_RTC6009_19652 (⟨⟨2025, 5, 15⟩, true, true, true, true, true, true, none, none⟩))
  | .readCA_6010_11 => interpretationOf library enactShopsCode enactShopsPlan
      .enactShops .enactShops enactShops_every_paragraph (.readCA_6010_11 ((true, true)))
  | .readCA_6010_40 => interpretationOf library enactShopsCode enactShopsPlan
      .enactShops .enactShops enactShops_every_paragraph (.readCA_6010_40 ((true, (true, true))))
  | .readCA_6010_4 => interpretationOf library enactShopsCode enactShopsPlan
      .enactShops .enactShops enactShops_every_paragraph ((let (x1,x2,x3) : Nat × Bool × Bool := (125, (true, false)); .readCA_6010_4 x1 x2 x3))
  | .readCA_6010_7 => interpretationOf library enactShopsCode enactShopsPlan
      .enactShops .enactShops enactShops_every_paragraph ((let (x1,x2,x3) : Bool × Bool × Nat := (true, (true, 125)); .readCA_6010_7 x1 x2 x3))
  | .readCA_6013 => interpretationOf library enactShopsCode enactShopsPlan
      .enactShops .enactShops enactShops_every_paragraph (.readCA_6013 (⟨true, true, true, true⟩))
  | .readCA_6016_3 => interpretationOf library enactShopsCode enactShopsPlan
      .enactShops .enactShops enactShops_every_paragraph (.readCA_6016_3 ((true, (true, false))))
  | .readCA_6016_5 => interpretationOf library enactShopsCode enactShopsPlan
      .enactShops .enactShops enactShops_every_paragraph (.readCA_6016_5 (.telecomLine))
  | .readCA_6016_RTC6016_194136 => interpretationOf library enactShopsCode enactShopsPlan
      .enactShops .enactShops enactShops_every_paragraph (.readCA_6016_RTC6016_194136 ((⟨2025, 5, 15⟩, (true, true))))
  | .readCA_6018_4 => interpretationOf library enactShopsCode enactShopsPlan
      .enactShops .enactShops enactShops_every_paragraph (.readCA_6018_4 (⟨true, .chiropractor, .vitaminMineralSupplementOrOrthotic⟩))
  | .readCA_6018_5 => interpretationOf library enactShopsCode enactShopsPlan
      .enactShops .enactShops enactShops_every_paragraph (.readCA_6018_5 (⟨true, .podiatrist, .footProsthesisOrInlay⟩))
  | .readCA_6018_7 => interpretationOf library enactShopsCode enactShopsPlan
      .enactShops .enactShops enactShops_every_paragraph (.readCA_6018_7 (⟨true, .hearingDispenser, .hearingAid⟩))
  | .readCA_6018_8 => interpretationOf library enactShopsCode enactShopsPlan
      .enactShops .enactShops enactShops_every_paragraph (.readCA_6018_8 (⟨true, .transportDepartment, .vehicleLeasebackForPassengerTransport⟩))
  | .readCA_6019 => interpretationOf library enactShopsCode enactShopsPlan
      .enactShops .enactShops enactShops_every_paragraph (.readCA_6019 ((true, (125, 125))))
  | .readCA_6020 => interpretationOf library enactShopsCode enactShopsPlan
      .enactShops .enactShops enactShops_every_paragraph (.readCA_6020 (⟨true, .xrayProducer, .filmForHumanDiagnosisNotCosmetic⟩))
  | .readCA_6025 => interpretationOf library enactShopsCode enactShopsPlan
      .enactShops .enactShops enactShops_every_paragraph (.readCA_6025 (6025))
  | .readCA_6028 => interpretationOf library enactShopsCode enactShopsPlan
      .enactShops .enactShops enactShops_every_paragraph (.readCA_6028 (true))
  | .readCA_6030 => interpretationOf library enactShopsCode enactShopsPlan
      .enactShops .enactShops enactShops_every_paragraph (.readCA_6030 (⟨true, true, true, true⟩))
  | .readCA_6040 => interpretationOf library enactShopsCode enactShopsPlan
      .enactShops .enactShops enactShops_every_paragraph (.readCA_6040 (6040))
  | .readCA_6043_1 => interpretationOf library enactShopsCode enactShopsPlan
      .enactShops .enactShops enactShops_every_paragraph (.readCA_6043_1 ((⟨true, true, (.cons .virtualCurrency []), (.cons .listing []), false, none, true, ⟨⟨⟨125, 125, 125⟩, ⟨125, 125, 125⟩⟩, ⟨⟨125, 125, 125⟩, ⟨125, 125, 125⟩⟩, true, (.onlyTradeShows 5 2025 true), true, true, true, true⟩, true, true, true⟩, (.electronics, true))))
  | .readCA_6045 => interpretationOf library enactShopsCode enactShopsPlan
      .enactShops .enactShops enactShops_every_paragraph (.readCA_6045 ((true, (false, true))))
  | .readCA_6263 => interpretationOf library enactShopsCode enactShopsPlan
      .enactShops .enactShops enactShops_every_paragraph ((let (x1,x2,x3) : Bool × Bool × Bool := (true, (true, true)); .readCA_6263 x1 x2 x3))
  | .readCA_6384 => interpretationOf library enactShopsCode enactShopsPlan
      .enactShops .enactShops enactShops_every_paragraph (.readCA_6384 ((.contractorRealtyInCalifornia, 125)))
  | .readCA_6386 => interpretationOf library enactShopsFromCA_6386Code enactShopsFromCA_6386Plan
      .enactShopsFromCA_6386 .enactShopsFromCA_6386 enactShopsFromCA_6386_every_paragraph ((let (x1,x2,x3) : Bool × Bool × Bool := (true, (true, true)); .readCA_6386 x1 x2 x3))
  | .readCA_6387 => interpretationOf library enactShopsFromCA_6386Code enactShopsFromCA_6386Plan
      .enactShopsFromCA_6386 .enactShopsFromCA_6386 enactShopsFromCA_6386_every_paragraph ((let (x1,x2,x3) : Bool × Bool × Bool := (true, (true, true)); .readCA_6387 x1 x2 x3))
  | .readCA_6405 => interpretationOf library enactShopsFromCA_6386Code enactShopsFromCA_6386Plan
      .enactShopsFromCA_6386 .enactShopsFromCA_6386 enactShopsFromCA_6386_every_paragraph (.readCA_6405 ((⟨⟨2025, 5, 15⟩, 125, true⟩, 125)))
  | .readCA_6410 => interpretationOf library enactShopsFromCA_6386Code enactShopsFromCA_6386Plan
      .enactShopsFromCA_6386 .enactShopsFromCA_6386 enactShopsFromCA_6386_every_paragraph (.readCA_6410 ((true, true)))
  | .readCA_6422_1 => interpretationOf library enactShopsFromCA_6386Code enactShopsFromCA_6386Plan
      .enactShopsFromCA_6386 .enactShopsFromCA_6386 enactShopsFromCA_6386_every_paragraph ((let (x1,x2,x3) : Bool × Bool × Bool := (true, (true, true)); .readCA_6422_1 x1 x2 x3))
  | .readCA_23561 => interpretationOf library enactSmallFirmCode enactSmallFirmPlan
      .enactSmallFirm .enactSmallFirm enactSmallFirm_every_paragraph (.readCA_23561 ((true, true)))
  | .readCA_23804 => interpretationOf library enactSmallFirmCode enactSmallFirmPlan
      .enactSmallFirm .enactSmallFirm enactSmallFirm_every_paragraph (.readCA_23804 ((20250101, (20250101, 20250101))))
  | .readCA_23807 => interpretationOf library enactSmallFirmCode enactSmallFirmPlan
      .enactSmallFirm .enactSmallFirm enactSmallFirm_every_paragraph (.readCA_23807 ((125, 125)))
  | .readCA_24612 => interpretationOf library enactSmallFirmCode enactSmallFirmPlan
      .enactSmallFirm .enactSmallFirm enactSmallFirm_every_paragraph (.readCA_24612 ("413(b)(6)"))
  | .readCA_17301_4 => interpretationOf library enactSourcedCode enactSourcedPlan
      .enactSourced .enactSourced enactSourced_every_paragraph (.readCA_17301_4 (⟨(.partYear ⟨125, 125⟩), 125, 125, 125, 125, 125, 125, 125⟩))
  | .readCA_17301_5 => interpretationOf library enactSourcedCode enactSourcedPlan
      .enactSourced .enactSourced enactSourced_every_paragraph (.readCA_17301_5 (⟨(.partYear ⟨125, 125⟩), 125, 125, 125, 125, 125, 125, 125⟩))
  | .readCA_17301 => interpretationOf library enactSourcedCode enactSourcedPlan
      .enactSourced .enactSourced enactSourced_every_paragraph (.readCA_17301 ((.partYear ⟨125, 125⟩)))
  | .readCA_17304 => interpretationOf library enactSourcedCode enactSourcedPlan
      .enactSourced .enactSourced enactSourced_every_paragraph (.readCA_17304 ((⟨(.partYear ⟨125, 125⟩), 125, 125, 125, 125, 125, 125, 125⟩, 125)))
  | .readCA_17306 => interpretationOf library enactSourcedCode enactSourcedPlan
      .enactSourced .enactSourced enactSourced_every_paragraph (.readCA_17306 (⟨(.partYear ⟨125, 125⟩), 125, 125, 125, 125, 125, 125, 125⟩))
  | .readCA_5301 => interpretationOf library enactSpecialAssetsCode enactSpecialAssetsPlan
      .enactSpecialAssets .enactSpecialAssets enactSpecialAssets_every_paragraph (.readCA_5301 (true))
  | .readCA_5391 => interpretationOf library enactSpecialAssetsCode enactSpecialAssetsPlan
      .enactSpecialAssets .enactSpecialAssets enactSpecialAssets_every_paragraph ((let (x1,x2) : Nat × TaxLaw.SpecialAssets.Aircraft := (125, ⟨true, .general, none, .privateParty, true, false, true, 125, 125, false, true, true, true, none⟩); .readCA_5391 x1 x2))
  | .readCA_5392 => interpretationOf library enactSpecialAssetsCode enactSpecialAssetsPlan
      .enactSpecialAssets .enactSpecialAssets enactSpecialAssets_every_paragraph (.readCA_5392 (true))
  | .readCA_5451 => interpretationOf library enactSpecialAssetsCode enactSpecialAssetsPlan
      .enactSpecialAssets .enactSpecialAssets enactSpecialAssets_every_paragraph ((let (x1,x2,x3) : Bool × Bool × Nat := (true, (true, 125)); .readCA_5451 x1 x2 x3))
  | .readCA_5452 => interpretationOf library enactSpecialAssetsCode enactSpecialAssetsPlan
      .enactSpecialAssets .enactSpecialAssets enactSpecialAssets_every_paragraph (.readCA_5452 (125))
  | .readCA_5453 => interpretationOf library enactSpecialAssetsCode enactSpecialAssetsPlan
      .enactSpecialAssets .enactSpecialAssets enactSpecialAssets_every_paragraph (.readCA_5453 (125))
  | .readCA_5456 => interpretationOf library enactSpecialAssetsCode enactSpecialAssetsPlan
      .enactSpecialAssets .enactSpecialAssets enactSpecialAssets_every_paragraph (.readCA_5456 (true))
  | .readCA_5720_5 => interpretationOf library enactSpecialAssetsCode enactSpecialAssetsPlan
      .enactSpecialAssets .enactSpecialAssets enactSpecialAssets_every_paragraph (.readCA_5720_5 ((.cons 125 [])))
  | .readCA_5720 => interpretationOf library enactSpecialAssetsCode enactSpecialAssetsPlan
      .enactSpecialAssets .enactSpecialAssets enactSpecialAssets_every_paragraph (.readCA_5720 (125))
  | .readCA_5721 => interpretationOf library enactSpecialAssetsCode enactSpecialAssetsPlan
      .enactSpecialAssets .enactSpecialAssets enactSpecialAssets_every_paragraph ((let (x1,x2) : Nat × TaxLaw.SpecialAssets.History := (125, ⟨true, 30, true, true, true, true, 125, true, false, none, (.here "sample")⟩); .readCA_5721 x1 x2))
  | .readCA_5761 => interpretationOf library enactSpecialAssetsCode enactSpecialAssetsPlan
      .enactSpecialAssets .enactSpecialAssets enactSpecialAssets_every_paragraph ((let (x1,x2) : Nat × TaxLaw.SpecialAssets.History := (125, ⟨true, 30, true, true, true, true, 125, true, false, none, (.here "sample")⟩); .readCA_5761 x1 x2))
  | .readCA_5762 => interpretationOf library enactSpecialAssetsCode enactSpecialAssetsPlan
      .enactSpecialAssets .enactSpecialAssets enactSpecialAssets_every_paragraph ((let (x1,x2) : Nat × List TaxLaw.Date := (125, (.cons ⟨2025, 5, 15⟩ [])); .readCA_5762 x1 x2))
  | .readCA_5763 => interpretationOf library enactSpecialAssetsCode enactSpecialAssetsPlan
      .enactSpecialAssets .enactSpecialAssets enactSpecialAssets_every_paragraph ((let (x1,x2,x3) : Nat × TaxLaw.Secured.Moment × TaxLaw.Secured.Moment := (125, (⟨⟨2025, 5, 15⟩, 125⟩, ⟨⟨2025, 5, 15⟩, 125⟩)); .readCA_5763 x1 x2 x3))
  | .readCA_5781 => interpretationOf library enactSpecialAssetsCode enactSpecialAssetsPlan
      .enactSpecialAssets .enactSpecialAssets enactSpecialAssets_every_paragraph (.readCA_5781 (true))
  | .readCA_5782 => interpretationOf library enactSpecialAssetsCode enactSpecialAssetsPlan
      .enactSpecialAssets .enactSpecialAssets enactSpecialAssets_every_paragraph ((let (x1,x2) : TaxLaw.Secured.Moment × TaxLaw.Secured.Moment := (⟨⟨2025, 5, 15⟩, 125⟩, ⟨⟨2025, 5, 15⟩, 125⟩); .readCA_5782 x1 x2))
  | .readCA_5800 => interpretationOf library enactSpecialAssetsCode enactSpecialAssetsPlan
      .enactSpecialAssets .enactSpecialAssets enactSpecialAssets_every_paragraph (.readCA_5800 (true))
  | .readCA_5811 => interpretationOf library enactSpecialAssetsCode enactSpecialAssetsPlan
      .enactSpecialAssets .enactSpecialAssets enactSpecialAssets_every_paragraph (.readCA_5811 ({ firstNewSale := { year := 1980, month := 7, day := 1 }, converted := false, permanentReal := false, dealerResaleAtBusiness := true, verifiedOrdinary2025 := true, base := California.Property.Base.continuing 120000 0, comparableWithAccessories := 96000, rented := true, separateSiteComponent := 25000, exemption := California.Property.Exemption.homeowner, total93Ppm := 10000, order2152_5 := false }))
  | .readCA_5840 => interpretationOf library enactSpecialAssetsCode enactSpecialAssetsPlan
      .enactSpecialAssets .enactSpecialAssets enactSpecialAssets_every_paragraph (.readCA_5840 (true))
  | .readCA_5900 => interpretationOf library enactSpecialAssetsCode enactSpecialAssetsPlan
      .enactSpecialAssets .enactSpecialAssets enactSpecialAssets_every_paragraph (.readCA_5900 (true))
  | .readCA_5902 => interpretationOf library enactSpecialAssetsCode enactSpecialAssetsPlan
      .enactSpecialAssets .enactSpecialAssets enactSpecialAssets_every_paragraph (.readCA_5902 (true))
  | .readCA_5903 => interpretationOf library enactSpecialAssetsCode enactSpecialAssetsPlan
      .enactSpecialAssets .enactSpecialAssets enactSpecialAssets_every_paragraph (.readCA_5903 (true))
  | .readCA_5908 => interpretationOf library enactSpecialAssetsCode enactSpecialAssetsPlan
      .enactSpecialAssets .enactSpecialAssets enactSpecialAssets_every_paragraph (.readCA_5908 (true))
  | .readUS_4219 => interpretationOf library enactSpecialExciseCode enactSpecialExcisePlan
      .enactSpecialExcise .enactSpecialExcise enactSpecialExcise_every_paragraph ((let (x1,x2) : Bool × Bool := (true, true); .readUS_4219 x1 x2))
  | .readUS_4291 => interpretationOf library enactSpecialExciseCode enactSpecialExcisePlan
      .enactSpecialExcise .enactSpecialExcise enactSpecialExcise_every_paragraph ((let (x1,x2) : Bool × Bool := (true, false); .readUS_4291 x1 x2))
  | .readUS_4293 => interpretationOf library enactSpecialExciseCode enactSpecialExcisePlan
      .enactSpecialExcise .enactSpecialExcise enactSpecialExcise_every_paragraph ((let (x1,x2,x3,x4) : Nat × Bool × Bool × Bool := (125, (true, (true, true))); .readUS_4293 x1 x2 x3 x4))
  | .readUS_4413 => interpretationOf library enactSpecialExciseCode enactSpecialExcisePlan
      .enactSpecialExcise .enactSpecialExcise enactSpecialExcise_every_paragraph (.readUS_4413 (1))
  | .readUS_4073 => interpretationOf library enactSpecialExciseCode enactSpecialExcisePlan
      .enactSpecialExcise .enactSpecialExcise enactSpecialExcise_every_paragraph (.readUS_4073 (⟨true, true, true, true, 125⟩))
  | .readUS_4227 => interpretationOf library enactSpecialExciseCode enactSpecialExcisePlan
      .enactSpecialExcise .enactSpecialExcise enactSpecialExcise_every_paragraph (.readUS_4227 (1))
  | .readUS_4405 => interpretationOf library enactSpecialExciseCode enactSpecialExcisePlan
      .enactSpecialExcise .enactSpecialExcise enactSpecialExcise_every_paragraph (.readUS_4405 (1))
  | .readUS_4414 => interpretationOf library enactSpecialExciseCode enactSpecialExcisePlan
      .enactSpecialExcise .enactSpecialExcise enactSpecialExcise_every_paragraph (.readUS_4414 (1))
  | .readCA_30001 => interpretationOf library enactStampedCode enactStampedPlan
      .enactStamped .enactStamped enactStamped_every_paragraph (.readCA_30001 (true))
  | .readCA_30102_5 => interpretationOf library enactStampedCode enactStampedPlan
      .enactStamped .enactStamped enactStamped_every_paragraph (.readCA_30102_5 (⟨⟨2025, 5, 15⟩, .snuff, 125, true, 3, true, true, true, .retailStockOrMachineForConsumerSale, (.federalControl true true), true⟩))
  | .readCA_30103 => interpretationOf library enactStampedCode enactStampedPlan
      .enactStamped .enactStamped enactStamped_every_paragraph (.readCA_30103 (⟨⟨2025, 5, 15⟩, .chew, 125, true, 3, true, true, true, .licensedDistributorRetention, (.manufacturer true), true⟩))
  | .readCA_30104 => interpretationOf library enactStampedCode enactStampedPlan
      .enactStamped .enactStamped enactStamped_every_paragraph (.readCA_30104 (⟨⟨2025, 5, 15⟩, .rollOwn, 125, true, 3, true, true, true, .sale, (.passengerService true), true⟩))
  | .readCA_30105_5 => interpretationOf library enactStampedCode enactStampedPlan
      .enactStamped .enactStamped enactStamped_every_paragraph (.readCA_30105_5 ({ day := { year := 2025, month := 7, day := 2 }, item := TaxLaw.TobaccoLaw.Item.roll { wrapper := TaxLaw.TobaccoLaw.Cover.noTobacco, likelyAsCigarette := true, thousandWeightMilliPounds := 2500, lengthHundredthInches := 400, saleOrComparableCentsEach := 50 } 400, bulkMilliPounds := 0, federalTaxableEvent := true, beforeDiscountWholesaleCents := 10000, here := true, aroseBefore := false, returnWithClaim := false, event := TaxLaw.Stamped.Event.ownershipUse, route := TaxLaw.Stamped.Relief.veteransCare true true, factsAllExemptionsAndTotalLotVerified := true }))
  | .readCA_30105 => interpretationOf library enactStampedCode enactStampedPlan
      .enactStamped .enactStamped enactStamped_every_paragraph (.readCA_30105 ({ day := { year := 2025, month := 7, day := 2 }, item := TaxLaw.TobaccoLaw.Item.roll { wrapper := TaxLaw.TobaccoLaw.Cover.noTobacco, likelyAsCigarette := true, thousandWeightMilliPounds := 2500, lengthHundredthInches := 400, saleOrComparableCentsEach := 50 } 400, bulkMilliPounds := 0, federalTaxableEvent := true, beforeDiscountWholesaleCents := 10000, here := true, aroseBefore := false, returnWithClaim := false, event := TaxLaw.Stamped.Event.sale, route := TaxLaw.Stamped.Relief.originalImporter true true, factsAllExemptionsAndTotalLotVerified := true }))
  | .readCA_30106 => interpretationOf library enactStampedCode enactStampedPlan
      .enactStamped .enactStamped enactStamped_every_paragraph (.readCA_30106 (⟨⟨2025, 5, 15⟩, .snuff, 125, true, 3, true, true, false, .licensedDistributorRetention, (.personal true true), true⟩))
  | .readCA_30107 => interpretationOf library enactStampedCode enactStampedPlan
      .enactStamped .enactStamped enactStamped_every_paragraph ((let (x1,x2) : TaxLaw.Stamped.Event × Nat := (.sale, 125); .readCA_30107 x1 x2))
  | .readCA_30131 => interpretationOf library enactStampedCode enactStampedPlan
      .enactStamped .enactStamped enactStamped_every_paragraph (.readCA_30131 (true))
  | .readCA_30166_1 => interpretationOf library enactStampedCode enactStampedPlan
      .enactStamped .enactStamped enactStamped_every_paragraph (.readCA_30166_1 (true))
  | .readCA_30448 => interpretationOf library enactStampedCode enactStampedPlan
      .enactStamped .enactStamped enactStamped_every_paragraph (.readCA_30448 (true))
  | .readCA_30473 => interpretationOf library enactStampedCode enactStampedPlan
      .enactStamped .enactStamped enactStamped_every_paragraph ((let (x1,x2) : Bool × Bool := (true, true); .readCA_30473 x1 x2))
  | .readCA_30480 => interpretationOf library enactStampedCode enactStampedPlan
      .enactStamped .enactStamped enactStamped_every_paragraph ((let (x1,x2,x3) : Bool × Bool × Nat := (true, (true, 125)); .readCA_30480 x1 x2 x3))
  | .readCA_17943 => interpretationOf library enactStateOwnerCode enactStateOwnerPlan
      .enactStateOwner .enactStateOwner enactStateOwner_every_paragraph (.readCA_17943 ((⟨.llc, true, false, true, true, ⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, (.some ⟨⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, true⟩), true, 82000, 125, 82000, (.some ⟨true, true, 125, 125, true⟩), (.some ⟨500, 500, true, true, 82000⟩), (.some 125), 125⟩, true)))
  | .readCA_31201 => interpretationOf library enactStateTradeCode enactStateTradePlan
      .enactStateTrade .enactStateTrade enactStateTrade_every_paragraph (.readCA_31201 (true))
  | .readCA_31203 => interpretationOf library enactStateTradeCode enactStateTradePlan
      .enactStateTrade .enactStateTrade enactStateTrade_every_paragraph (.readCA_31203 ({ principalHeavyEquipmentRental := true, naics2012 := 532412, coveredRentalProperty := true, priceIncludingSeparateNonRentalCents := 105000, separateNonRentalCents := 5000, reimbursementCents := 750, expressTerm := true, separatelyStatedAndCharged := true, presumptionRebutted := false, adjudicatedAgreement := none }))
  | .readCA_32152 => interpretationOf library enactStateTradeCode enactStateTradePlan
      .enactStateTrade .enactStateTrade enactStateTrade_every_paragraph (.readCA_32152 (true))
  | .readCA_32203 => interpretationOf library enactStateTradeCode enactStateTradePlan
      .enactStateTrade .enactStateTrade enactStateTrade_every_paragraph (.readCA_32203 (true))
  | .readCA_32452_1 => interpretationOf library enactStateTradeCode enactStateTradePlan
      .enactStateTrade .enactStateTrade enactStateTrade_every_paragraph (.readCA_32452_1 ({ category := TaxLaw.DrinkTaxes.StateKind.distilled, abvBps := 4000, unitMilliliters := 750, count := 12000, principalApplies := true, surtaxApplies := true, classificationAndAllExemptionsChecked := true }))
  | .readCA_32552 => interpretationOf library enactStateTradeCode enactStateTradePlan
      .enactStateTrade .enactStateTrade enactStateTrade_every_paragraph (.readCA_32552 (true))
  | .readUS_2103 => interpretationOf library enactSuccessionCode enactSuccessionPlan
      .enactSuccession .enactSuccession enactSuccession_every_paragraph (.readUS_2103 ((.cons ⟨125, (.physical true)⟩ [])))
  | .readUS_2205 => interpretationOf library enactSuccessionCode enactSuccessionPlan
      .enactSuccession .enactSuccession enactSuccession_every_paragraph ((let (x1,x2,x3,x4) : Bool × Nat × Bool × Bool := (true, (125, (true, true))); .readUS_2205 x1 x2 x3 x4))
  | .readUS_2206 => interpretationOf library enactSuccessionCode enactSuccessionPlan
      .enactSuccession .enactSuccession enactSuccession_every_paragraph ((let (x1,x2) : Bool × TaxLaw.Succession.Reimbursement := (true, ⟨125, 82000, 125, true, false, true, 125, 125, true⟩); .readUS_2206 x1 x2))
  | .readUS_2207 => interpretationOf library enactSuccessionCode enactSuccessionPlan
      .enactSuccession .enactSuccession enactSuccession_every_paragraph ((let (x1,x2) : Bool × TaxLaw.Succession.Reimbursement := (true, ⟨125, 82000, 125, true, false, true, 125, 125, true⟩); .readUS_2207 x1 x2))
  | .readCA_75_18 => interpretationOf library enactSuppCode enactSuppPlan
      .enactSupp .enactSupp enactSupp_every_paragraph (.readCA_75_18 ((⟨2025, 5, 15⟩, (125, ⟨125, .april2212, 125, 125⟩))))
  | .readCA_75_2 => interpretationOf library enactSuppCode enactSuppPlan
      .enactSupp .enactSupp enactSupp_every_paragraph (.readCA_75_2 (⟨2025, 5, 15⟩))
  | .readCA_75_3 => interpretationOf library enactSuppCode enactSuppPlan
      .enactSupp .enactSupp enactSupp_every_paragraph (.readCA_75_3 (⟨2025, 5, 15⟩))
  | .readCA_75_42 => interpretationOf library enactSuppCode enactSuppPlan
      .enactSupp .enactSupp enactSupp_every_paragraph (.readCA_75_42 ((true, 125)))
  | .readCA_75_4 => interpretationOf library enactSuppCode enactSuppPlan
      .enactSupp .enactSupp enactSupp_every_paragraph (.readCA_75_4 ((125, 125)))
  | .readCA_75_50 => interpretationOf library enactSuppCode enactSuppPlan
      .enactSupp .enactSupp enactSupp_every_paragraph (.readCA_75_50 ((true, 125)))
  | .readCA_75_6 => interpretationOf library enactSuppCode enactSuppPlan
      .enactSupp .enactSupp enactSupp_every_paragraph (.readCA_75_6 (⟨2025, 5, 15⟩))
  | .readCA_75_80 => interpretationOf library enactSuppCode enactSuppPlan
      .enactSupp .enactSupp enactSupp_every_paragraph (.readCA_75_80 ((⟨2025, 5, 15⟩, ⟨true, .manufactured5800, true, true⟩)))
  | .readCA_75_8 => interpretationOf library enactSuppCode enactSuppPlan
      .enactSupp .enactSupp enactSupp_every_paragraph (.readCA_75_8 ((⟨true, .manufactured5800, true, true⟩, (⟨2025, 5, 15⟩, 125))))
  | .readCA_75_9 => interpretationOf library enactSuppCode enactSuppPlan
      .enactSupp .enactSupp enactSupp_every_paragraph (.readCA_75_9 ((125, (125, none))))
  | .readCA_17677 => interpretationOf library enactTaxExemptCode enactTaxExemptPlan
      .enactTaxExempt .enactTaxExempt enactTaxExempt_every_paragraph (.readCA_17677 (⟨true, true, true, true⟩))
  | .readCA_23701y => interpretationOf library enactTaxExemptCode enactTaxExemptPlan
      .enactTaxExempt .enactTaxExempt enactTaxExempt_every_paragraph (.readCA_23701y ((true, .realEstate)))
  | .readCA_23704_3 => interpretationOf library enactTaxExemptCode enactTaxExemptPlan
      .enactTaxExempt .enactTaxExempt enactTaxExempt_every_paragraph (.readCA_23704_3 ((true, true)))
  | .readCA_23706 => interpretationOf library enactTaxExemptCode enactTaxExemptPlan
      .enactTaxExempt .enactTaxExempt enactTaxExempt_every_paragraph (.readCA_23706 ((true, 20250101)))
  | .readCA_23710 => interpretationOf library enactTaxExemptCode enactTaxExemptPlan
      .enactTaxExempt .enactTaxExempt enactTaxExempt_every_paragraph (.readCA_23710 ((true, true)))
  | .readUS_515 => interpretationOf library enactTaxExemptCode enactTaxExemptPlan
      .enactTaxExempt .enactTaxExempt enactTaxExempt_every_paragraph (.readUS_515 ((125, 125)))
  | .readUS_526 => interpretationOf library enactTaxExemptCode enactTaxExemptPlan
      .enactTaxExempt .enactTaxExempt enactTaxExempt_every_paragraph (.readUS_526 (⟨true, 82000, 82000, 82000⟩))

def catalog : List Code := [
  .readCA_6001, .readCA_6003, .readCA_6004, .readCA_6005, .readCA_6006_6,
  .readCA_6009_RTC6009_19652, .readCA_6010_11, .readCA_6010_40, .readCA_6010_4, .readCA_6010_7,
  .readCA_6013, .readCA_6016_3, .readCA_6016_5, .readCA_6016_RTC6016_194136, .readCA_6018_4,
  .readCA_6018_5, .readCA_6018_7, .readCA_6018_8, .readCA_6019, .readCA_6020,
  .readCA_6025, .readCA_6028, .readCA_6030, .readCA_6040, .readCA_6043_1,
  .readCA_6045, .readCA_6263, .readCA_6384, .readCA_6386, .readCA_6387,
  .readCA_6405, .readCA_6410, .readCA_6422_1, .readCA_23561, .readCA_23804,
  .readCA_23807, .readCA_24612, .readCA_17301_4, .readCA_17301_5, .readCA_17301,
  .readCA_17304, .readCA_17306, .readCA_5301, .readCA_5391, .readCA_5392,
  .readCA_5451, .readCA_5452, .readCA_5453, .readCA_5456, .readCA_5720_5,
  .readCA_5720, .readCA_5721, .readCA_5761, .readCA_5762, .readCA_5763,
  .readCA_5781, .readCA_5782, .readCA_5800, .readCA_5811, .readCA_5840,
  .readCA_5900, .readCA_5902, .readCA_5903, .readCA_5908, .readUS_4219,
  .readUS_4291, .readUS_4293, .readUS_4413, .readUS_4073, .readUS_4227,
  .readUS_4405, .readUS_4414, .readCA_30001, .readCA_30102_5, .readCA_30103,
  .readCA_30104, .readCA_30105_5, .readCA_30105, .readCA_30106, .readCA_30107,
  .readCA_30131, .readCA_30166_1, .readCA_30448, .readCA_30473, .readCA_30480,
  .readCA_17943, .readCA_31201, .readCA_31203, .readCA_32152, .readCA_32203,
  .readCA_32452_1, .readCA_32552, .readUS_2103, .readUS_2205, .readUS_2206,
  .readUS_2207, .readCA_75_18, .readCA_75_2, .readCA_75_3, .readCA_75_42,
  .readCA_75_4, .readCA_75_50, .readCA_75_6, .readCA_75_80, .readCA_75_8,
  .readCA_75_9, .readCA_17677, .readCA_23701y, .readCA_23704_3, .readCA_23706,
  .readCA_23710, .readUS_515, .readUS_526]
end TaxLaw.SectionDecisionsEnactShopsLaw
