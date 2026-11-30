import TaxLaw.SectionDecisionsEnactHistoricalLeviesRules
namespace TaxLaw.SectionDecisionsEnactHistoricalLeviesLaw
open Lean
open TaxLaw.SectionDecisionsLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def enactHistoricalLeviesCode : EnactHistoricalLeviesInput → Code
  | .readCA_36006 .. => .readCA_36006
  | .readCA_36011 .. => .readCA_36011
  | .readCA_36032 .. => .readCA_36032
  | .readCA_36033 .. => .readCA_36033
  | .readCA_36035 .. => .readCA_36035
  | .readCA_36037 .. => .readCA_36037
  | .readCA_36042 .. => .readCA_36042
  | .readUS_5822 .. => .readUS_5822
  | .readUS_5843 .. => .readUS_5843
  | .readUS_5847 .. => .readUS_5847
  | .readUS_5849 .. => .readUS_5849

theorem enactHistoricalLevies_every_paragraph (x : EnactHistoricalLeviesInput) :
    coveredRows (enactHistoricalLeviesPlan x) (enactHistoricalLeviesCode x).words ∧
    consequence ⟨enactHistoricalLeviesCode x,some true,.enactHistoricalLevies x⟩ = .effect (.enactHistoricalLevies (decidePlan (enactHistoricalLeviesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactImprovementCode : EnactImprovementInput → Code
  | .readCA_24355_5 .. => .readCA_24355_5
  | .readCA_24364 .. => .readCA_24364
  | .readCA_24373 .. => .readCA_24373

theorem enactImprovement_every_paragraph (x : EnactImprovementInput) :
    coveredRows (enactImprovementPlan x) (enactImprovementCode x).words ∧
    consequence ⟨enactImprovementCode x,some true,.enactImprovement x⟩ = .effect (.enactImprovement (decidePlan (enactImprovementPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactIncentivesCode : EnactIncentivesInput → Code
  | .readCA_17057_5 .. => .readCA_17057_5
  | .readCA_23610_4 .. => .readCA_23610_4

theorem enactIncentives_every_paragraph (x : EnactIncentivesInput) :
    coveredRows (enactIncentivesPlan x) (enactIncentivesCode x).words ∧
    consequence ⟨enactIncentivesCode x,some true,.enactIncentives x⟩ = .effect (.enactIncentives (decidePlan (enactIncentivesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactInsurersCode : EnactInsurersInput → Code
  | .readCA_12004 .. => .readCA_12004
  | .readCA_12006 .. => .readCA_12006
  | .readCA_12007 .. => .readCA_12007
  | .readCA_12008 .. => .readCA_12008
  | .readCA_12103 .. => .readCA_12103
  | .readCA_12107 .. => .readCA_12107
  | .readCA_12203 .. => .readCA_12203
  | .readCA_12255 .. => .readCA_12255
  | .readCA_12256 .. => .readCA_12256
  | .readCA_12281 .. => .readCA_12281
  | .readCA_12287 .. => .readCA_12287
  | .readCA_12289 .. => .readCA_12289
  | .readCA_12306 .. => .readCA_12306
  | .readCA_12414 .. => .readCA_12414
  | .readCA_12425 .. => .readCA_12425
  | .readCA_12426 .. => .readCA_12426
  | .readCA_12430 .. => .readCA_12430
  | .readCA_12432 .. => .readCA_12432
  | .readCA_12492 .. => .readCA_12492
  | .readCA_12633 .. => .readCA_12633
  | .readCA_12634 .. => .readCA_12634
  | .readCA_12635 .. => .readCA_12635
  | .readCA_12637 .. => .readCA_12637
  | .readCA_12676 .. => .readCA_12676
  | .readCA_12677 .. => .readCA_12677
  | .readCA_12678 .. => .readCA_12678
  | .readCA_12680 .. => .readCA_12680
  | .readCA_12691 .. => .readCA_12691

theorem enactInsurers_every_paragraph (x : EnactInsurersInput) :
    coveredRows (enactInsurersPlan x) (enactInsurersCode x).words ∧
    consequence ⟨enactInsurersCode x,some true,.enactInsurers x⟩ = .effect (.enactInsurers (decidePlan (enactInsurersPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactInsurersFromCA_12832Code : EnactInsurersFromCA_12832Input → Code
  | .readCA_12832 .. => .readCA_12832
  | .readCA_12980 .. => .readCA_12980
  | .readCA_12981 .. => .readCA_12981
  | .readCA_12982 .. => .readCA_12982
  | .readCA_12983_5 .. => .readCA_12983_5
  | .readCA_13105 .. => .readCA_13105
  | .readCA_13107 .. => .readCA_13107
  | .readCA_13153 .. => .readCA_13153
  | .readCA_13170 .. => .readCA_13170
  | .readCA_13221 .. => .readCA_13221
  | .readUS_4374 .. => .readUS_4374
  | .readCA_12205 .. => .readCA_12205

theorem enactInsurersFromCA_12832_every_paragraph (x : EnactInsurersFromCA_12832Input) :
    coveredRows (enactInsurersFromCA_12832Plan x) (enactInsurersFromCA_12832Code x).words ∧
    consequence ⟨enactInsurersFromCA_12832Code x,some true,.enactInsurersFromCA_12832 x⟩ = .effect (.enactInsurersFromCA_12832 (decidePlan (enactInsurersFromCA_12832Plan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactInterestCode : EnactInterestInput → Code
  | .readCA_17230 .. => .readCA_17230

theorem enactInterest_every_paragraph (x : EnactInterestInput) :
    coveredRows (enactInterestPlan x) (enactInterestCode x).words ∧
    consequence ⟨enactInterestCode x,some true,.enactInterest x⟩ = .effect (.enactInterest (decidePlan (enactInterestPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactInternationalCode : EnactInternationalInput → Code
  | .readUS_6688 .. => .readUS_6688

theorem enactInternational_every_paragraph (x : EnactInternationalInput) :
    coveredRows (enactInternationalPlan x) (enactInternationalCode x).words ∧
    consequence ⟨enactInternationalCode x,some true,.enactInternational x⟩ = .effect (.enactInternational (decidePlan (enactInternationalPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactLeasesCode : EnactLeasesInput → Code
  | .readCA_6006_1 .. => .readCA_6006_1
  | .readCA_6010_1 .. => .readCA_6010_1
  | .readCA_6367 .. => .readCA_6367
  | .readCA_6390 .. => .readCA_6390

theorem enactLeases_every_paragraph (x : EnactLeasesInput) :
    coveredRows (enactLeasesPlan x) (enactLeasesCode x).words ∧
    consequence ⟨enactLeasesCode x,some true,.enactLeases x⟩ = .effect (.enactLeases (decidePlan (enactLeasesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactLegacyCode : EnactLegacyInput → Code
  | .readCA_13401 .. => .readCA_13401
  | .readCA_13403 .. => .readCA_13403
  | .readCA_13404 .. => .readCA_13404
  | .readCA_13405 .. => .readCA_13405
  | .readCA_13406 .. => .readCA_13406
  | .readCA_13407 .. => .readCA_13407
  | .readCA_13408 .. => .readCA_13408
  | .readCA_13409 .. => .readCA_13409
  | .readCA_13410 .. => .readCA_13410
  | .readCA_13503 .. => .readCA_13503
  | .readCA_13504 .. => .readCA_13504
  | .readCA_13510 .. => .readCA_13510
  | .readCA_13518 .. => .readCA_13518
  | .readCA_13519 .. => .readCA_13519
  | .readCA_13520 .. => .readCA_13520
  | .readCA_13532 .. => .readCA_13532
  | .readCA_13551 .. => .readCA_13551
  | .readCA_13555 .. => .readCA_13555
  | .readCA_13557 .. => .readCA_13557
  | .readCA_13617 .. => .readCA_13617
  | .readCA_13621 .. => .readCA_13621
  | .readCA_13681 .. => .readCA_13681
  | .readCA_13682 .. => .readCA_13682
  | .readCA_13684 .. => .readCA_13684
  | .readCA_13801 .. => .readCA_13801
  | .readCA_13810_1 .. => .readCA_13810_1
  | .readCA_13810_4 .. => .readCA_13810_4
  | .readCA_13820_10 .. => .readCA_13820_10

theorem enactLegacy_every_paragraph (x : EnactLegacyInput) :
    coveredRows (enactLegacyPlan x) (enactLegacyCode x).words ∧
    consequence ⟨enactLegacyCode x,some true,.enactLegacy x⟩ = .effect (.enactLegacy (decidePlan (enactLegacyPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactLegacyFromCA_13820_13Code : EnactLegacyFromCA_13820_13Input → Code
  | .readCA_13820_13 .. => .readCA_13820_13
  | .readCA_13820_1 .. => .readCA_13820_1
  | .readCA_13820_2 .. => .readCA_13820_2
  | .readCA_13820_3 .. => .readCA_13820_3
  | .readCA_13820_4 .. => .readCA_13820_4
  | .readCA_13820_5 .. => .readCA_13820_5
  | .readCA_13820_6 .. => .readCA_13820_6
  | .readCA_13820_8 .. => .readCA_13820_8
  | .readCA_13830_10 .. => .readCA_13830_10
  | .readCA_13830_11 .. => .readCA_13830_11
  | .readCA_13830_12 .. => .readCA_13830_12
  | .readCA_13830_2 .. => .readCA_13830_2
  | .readCA_13830_5 .. => .readCA_13830_5
  | .readCA_13830_6 .. => .readCA_13830_6
  | .readCA_13830_9 .. => .readCA_13830_9
  | .readCA_14010 .. => .readCA_14010
  | .readCA_14011 .. => .readCA_14011
  | .readCA_14012 .. => .readCA_14012
  | .readCA_14013 .. => .readCA_14013
  | .readCA_14204 .. => .readCA_14204
  | .readCA_14205 .. => .readCA_14205
  | .readCA_14206 .. => .readCA_14206
  | .readCA_14252 .. => .readCA_14252
  | .readCA_14301 .. => .readCA_14301
  | .readCA_16703 .. => .readCA_16703
  | .readCA_16704 .. => .readCA_16704
  | .readCA_16722 .. => .readCA_16722
  | .readCA_16732 .. => .readCA_16732

theorem enactLegacyFromCA_13820_13_every_paragraph (x : EnactLegacyFromCA_13820_13Input) :
    coveredRows (enactLegacyFromCA_13820_13Plan x) (enactLegacyFromCA_13820_13Code x).words ∧
    consequence ⟨enactLegacyFromCA_13820_13Code x,some true,.enactLegacyFromCA_13820_13 x⟩ = .effect (.enactLegacyFromCA_13820_13 (decidePlan (enactLegacyFromCA_13820_13Plan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .readCA_36006 => interpretationOf library enactHistoricalLeviesCode enactHistoricalLeviesPlan
      .enactHistoricalLevies .enactHistoricalLevies enactHistoricalLevies_every_paragraph (.readCA_36006 (true))
  | .readCA_36011 => interpretationOf library enactHistoricalLeviesCode enactHistoricalLeviesPlan
      .enactHistoricalLevies .enactHistoricalLevies enactHistoricalLevies_every_paragraph (.readCA_36011 ({ day := { year := 2025, month := 12, day := 31 }, totalSection6012Cents := 500000, officialBuyerExemptionCents := 100000, separateSalesTaxBaseCents := 500000, uniformSitus := California.Sales.Location.verifiedAllIn 72500 }))
  | .readCA_36032 => interpretationOf library enactHistoricalLeviesCode enactHistoricalLeviesPlan
      .enactHistoricalLevies .enactHistoricalLevies enactHistoricalLevies_every_paragraph (.readCA_36032 (⟨2025, 5, 15⟩))
  | .readCA_36033 => interpretationOf library enactHistoricalLeviesCode enactHistoricalLeviesPlan
      .enactHistoricalLevies .enactHistoricalLevies enactHistoricalLevies_every_paragraph (.readCA_36033 (⟨2025, 5, 15⟩))
  | .readCA_36035 => interpretationOf library enactHistoricalLeviesCode enactHistoricalLeviesPlan
      .enactHistoricalLevies .enactHistoricalLevies enactHistoricalLevies_every_paragraph (.readCA_36035 (true))
  | .readCA_36037 => interpretationOf library enactHistoricalLeviesCode enactHistoricalLeviesPlan
      .enactHistoricalLevies .enactHistoricalLevies enactHistoricalLevies_every_paragraph (.readCA_36037 ((true, (true, (125, true)))))
  | .readCA_36042 => interpretationOf library enactHistoricalLeviesCode enactHistoricalLeviesPlan
      .enactHistoricalLevies .enactHistoricalLevies enactHistoricalLevies_every_paragraph (.readCA_36042 (true))
  | .readUS_5822 => interpretationOf library enactHistoricalLeviesCode enactHistoricalLeviesPlan
      .enactHistoricalLevies .enactHistoricalLevies enactHistoricalLevies_every_paragraph (.readUS_5822 (true))
  | .readUS_5843 => interpretationOf library enactHistoricalLeviesCode enactHistoricalLeviesPlan
      .enactHistoricalLevies .enactHistoricalLevies enactHistoricalLevies_every_paragraph (.readUS_5843 (true))
  | .readUS_5847 => interpretationOf library enactHistoricalLeviesCode enactHistoricalLeviesPlan
      .enactHistoricalLevies .enactHistoricalLevies enactHistoricalLevies_every_paragraph (.readUS_5847 (true))
  | .readUS_5849 => interpretationOf library enactHistoricalLeviesCode enactHistoricalLeviesPlan
      .enactHistoricalLevies .enactHistoricalLevies enactHistoricalLevies_every_paragraph (.readUS_5849 (true))
  | .readCA_24355_5 => interpretationOf library enactImprovementCode enactImprovementPlan
      .enactImprovement .enactImprovement enactImprovement_every_paragraph (.readCA_24355_5 (⟨true, false, false, false, 125, 5, 125, true⟩))
  | .readCA_24364 => interpretationOf library enactImprovementCode enactImprovementPlan
      .enactImprovement .enactImprovement enactImprovement_every_paragraph (.readCA_24364 (⟨true, false, false, 0⟩))
  | .readCA_24373 => interpretationOf library enactImprovementCode enactImprovementPlan
      .enactImprovement .enactImprovement enactImprovement_every_paragraph (.readCA_24373 (⟨4, 1, 100, 1940⟩))
  | .readCA_17057_5 => interpretationOf library enactIncentivesCode enactIncentivesPlan
      .enactIncentives .enactIncentives enactIncentives_every_paragraph (.readCA_17057_5 ((125, 125)))
  | .readCA_23610_4 => interpretationOf library enactIncentivesCode enactIncentivesPlan
      .enactIncentives .enactIncentives enactIncentives_every_paragraph (.readCA_23610_4 ((125, 125)))
  | .readCA_12004 => interpretationOf library enactInsurersCode enactInsurersPlan
      .enactInsurers .enactInsurers enactInsurers_every_paragraph (.readCA_12004 ((.privateInsurer, ⟨true, true, true, true, true, true⟩)))
  | .readCA_12006 => interpretationOf library enactInsurersCode enactInsurersPlan
      .enactInsurers .enactInsurers enactInsurers_every_paragraph (.readCA_12006 (false))
  | .readCA_12007 => interpretationOf library enactInsurersCode enactInsurersPlan
      .enactInsurers .enactInsurers enactInsurers_every_paragraph (.readCA_12007 (false))
  | .readCA_12008 => interpretationOf library enactInsurersCode enactInsurersPlan
      .enactInsurers .enactInsurers enactInsurers_every_paragraph (.readCA_12008 (false))
  | .readCA_12103 => interpretationOf library enactInsurersCode enactInsurersPlan
      .enactInsurers .enactInsurers enactInsurers_every_paragraph (.readCA_12103 (⟨3, (.cons ⟨2025, 180000, 1200000, 30000, 10000, 60000, 60000, 60000, 350000, 30000, 405000, 6000, 200000, 2500000, 10000⟩ (.cons ⟨2024, 200000, 1000000, 30000, 10000, 60000, 60000, 60000, 750000, 30000, 280000, 6000, 200000, 2500000, 10000⟩ (.cons ⟨2023, 100000, 800000, 30000, 10000, 60000, 60000, 60000, 250000, 30000, 120000, 6000, 200000, 2500000, 10000⟩ []))), true⟩))
  | .readCA_12107 => interpretationOf library enactInsurersCode enactInsurersPlan
      .enactInsurers .enactInsurers enactInsurers_every_paragraph (.readCA_12107 ((125, true)))
  | .readCA_12203 => interpretationOf library enactInsurersCode enactInsurersPlan
      .enactInsurers .enactInsurers enactInsurers_every_paragraph (.readCA_12203 ((.compensationFund, (125, 125))))
  | .readCA_12255 => interpretationOf library enactInsurersCode enactInsurersPlan
      .enactInsurers .enactInsurers enactInsurers_every_paragraph (.readCA_12255 ((true, (125, 125))))
  | .readCA_12256 => interpretationOf library enactInsurersCode enactInsurersPlan
      .enactInsurers .enactInsurers enactInsurers_every_paragraph (.readCA_12256 ((0, (0, 0))))
  | .readCA_12281 => interpretationOf library enactInsurersCode enactInsurersPlan
      .enactInsurers .enactInsurers enactInsurers_every_paragraph (.readCA_12281 ((125, (true, true))))
  | .readCA_12287 => interpretationOf library enactInsurersCode enactInsurersPlan
      .enactInsurers .enactInsurers enactInsurers_every_paragraph (.readCA_12287 ({ kind := TaxLaw.Insurers.Liability.retaliation, annualForThresholdCents := 3200000, requiredPrincipalCents := 1000000, method := { electronic := true, startedOrOtherDate := 100, nextBankingDay := 101, creditedByBank := 102 }, originalDueDay := 100, operativeDueDay := 100, nextBusinessDayAfterDue := 101, annualDueDay := 100, findings := { causeFound := true, beyondControlFound := false, ordinaryCareNoWillfulNeglect := true, statementUnderPerjury := true, disasterFound := false, reliefGrantedByBoard := false, interestReliefGrantedByBoard := false }, inequityFound := true, dailyRequested := false, allPenaltiesRelieved := false, annualBPEachStartedMonth := [1000], annualBPEachDay := [1000], daysRatesAndCompetentAgencyFindingsEstablished := true }))
  | .readCA_12289 => interpretationOf library enactInsurersCode enactInsurersPlan
      .enactInsurers .enactInsurers enactInsurers_every_paragraph (.readCA_12289 ((true, false)))
  | .readCA_12306 => interpretationOf library enactInsurersCode enactInsurersPlan
      .enactInsurers .enactInsurers enactInsurers_every_paragraph (.readCA_12306 ((true, (125, 125))))
  | .readCA_12414 => interpretationOf library enactInsurersCode enactInsurersPlan
      .enactInsurers .enactInsurers enactInsurers_every_paragraph (.readCA_12414 ((125, (125, (125, 125)))))
  | .readCA_12425 => interpretationOf library enactInsurersCode enactInsurersPlan
      .enactInsurers .enactInsurers enactInsurers_every_paragraph (.readCA_12425 ((125, 125)))
  | .readCA_12426 => interpretationOf library enactInsurersCode enactInsurersPlan
      .enactInsurers .enactInsurers enactInsurers_every_paragraph (.readCA_12426 ((125, (125, (125, 125)))))
  | .readCA_12430 => interpretationOf library enactInsurersCode enactInsurersPlan
      .enactInsurers .enactInsurers enactInsurers_every_paragraph (.readCA_12430 ((125, (125, (true, true)))))
  | .readCA_12432 => interpretationOf library enactInsurersCode enactInsurersPlan
      .enactInsurers .enactInsurers enactInsurers_every_paragraph (.readCA_12432 ((125, (false, (none, (false, false))))))
  | .readCA_12492 => interpretationOf library enactInsurersCode enactInsurersPlan
      .enactInsurers .enactInsurers enactInsurers_every_paragraph (.readCA_12492 (125))
  | .readCA_12633 => interpretationOf library enactInsurersCode enactInsurersPlan
      .enactInsurers .enactInsurers enactInsurers_every_paragraph (.readCA_12633 ((125, ⟨⟨true, false, 125, 125, true, true, true, true⟩, true, none, true, true, true, (.cons (⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩) []), ⟨2025, 5, 15⟩, true, true, none, true, true, 92, true, none, none, true⟩)))
  | .readCA_12634 => interpretationOf library enactInsurersCode enactInsurersPlan
      .enactInsurers .enactInsurers enactInsurers_every_paragraph (.readCA_12634 ((125, ⟨⟨true, false, 125, 125, true, true, true, true⟩, true, none, true, true, true, (.cons (⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩) []), ⟨2025, 5, 15⟩, true, true, none, true, true, 92, true, none, none, true⟩)))
  | .readCA_12635 => interpretationOf library enactInsurersCode enactInsurersPlan
      .enactInsurers .enactInsurers enactInsurers_every_paragraph (.readCA_12635 ((125, ⟨⟨true, false, 125, 125, true, true, true, true⟩, true, none, true, true, true, (.cons (⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩) []), ⟨2025, 5, 15⟩, true, true, none, true, true, 92, true, none, none, true⟩)))
  | .readCA_12637 => interpretationOf library enactInsurersCode enactInsurersPlan
      .enactInsurers .enactInsurers enactInsurers_every_paragraph (.readCA_12637 ((⟨true, true, true, true, true, true, true⟩, 12258)))
  | .readCA_12676 => interpretationOf library enactInsurersCode enactInsurersPlan
      .enactInsurers .enactInsurers enactInsurers_every_paragraph (.readCA_12676 ((⟨2025, 5, 15⟩, (⟨2025, 5, 15⟩, (true, (true, true))))))
  | .readCA_12677 => interpretationOf library enactInsurersCode enactInsurersPlan
      .enactInsurers .enactInsurers enactInsurers_every_paragraph (.readCA_12677 (true))
  | .readCA_12678 => interpretationOf library enactInsurersCode enactInsurersPlan
      .enactInsurers .enactInsurers enactInsurers_every_paragraph (.readCA_12678 (true))
  | .readCA_12680 => interpretationOf library enactInsurersCode enactInsurersPlan
      .enactInsurers .enactInsurers enactInsurers_every_paragraph (.readCA_12680 (true))
  | .readCA_12691 => interpretationOf library enactInsurersCode enactInsurersPlan
      .enactInsurers .enactInsurers enactInsurers_every_paragraph (.readCA_12691 ((true, 125)))
  | .readCA_12832 => interpretationOf library enactInsurersFromCA_12832Code enactInsurersFromCA_12832Plan
      .enactInsurersFromCA_12832 .enactInsurersFromCA_12832 enactInsurersFromCA_12832_every_paragraph (.readCA_12832 ((true, (true, true))))
  | .readCA_12980 => interpretationOf library enactInsurersFromCA_12832Code enactInsurersFromCA_12832Plan
      .enactInsurersFromCA_12832 .enactInsurersFromCA_12832 enactInsurersFromCA_12832_every_paragraph (.readCA_12980 ((⟨6, true, none, ⟨2000, 4, 28⟩, none, none, true, 100, 2, 365⟩, ⟨2027, 7, 1⟩)))
  | .readCA_12981 => interpretationOf library enactInsurersFromCA_12832Code enactInsurersFromCA_12832Plan
      .enactInsurersFromCA_12832 .enactInsurersFromCA_12832 enactInsurersFromCA_12832_every_paragraph (.readCA_12981 (30))
  | .readCA_12982 => interpretationOf library enactInsurersFromCA_12832Code enactInsurersFromCA_12832Plan
      .enactInsurersFromCA_12832 .enactInsurersFromCA_12832 enactInsurersFromCA_12832_every_paragraph (.readCA_12982 (true))
  | .readCA_12983_5 => interpretationOf library enactInsurersFromCA_12832Code enactInsurersFromCA_12832Plan
      .enactInsurersFromCA_12832 .enactInsurersFromCA_12832 enactInsurersFromCA_12832_every_paragraph (.readCA_12983_5 ((⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩)))
  | .readCA_13105 => interpretationOf library enactInsurersFromCA_12832Code enactInsurersFromCA_12832Plan
      .enactInsurersFromCA_12832 .enactInsurersFromCA_12832 enactInsurersFromCA_12832_every_paragraph (.readCA_13105 (true))
  | .readCA_13107 => interpretationOf library enactInsurersFromCA_12832Code enactInsurersFromCA_12832Plan
      .enactInsurersFromCA_12832 .enactInsurersFromCA_12832 enactInsurersFromCA_12832_every_paragraph (.readCA_13107 ((⟨2025, 2025, (.some 2025), (.some 2025), 2025⟩, false)))
  | .readCA_13153 => interpretationOf library enactInsurersFromCA_12832Code enactInsurersFromCA_12832Plan
      .enactInsurersFromCA_12832 .enactInsurersFromCA_12832 enactInsurersFromCA_12832_every_paragraph (.readCA_13153 ((.compensationFund, 125)))
  | .readCA_13170 => interpretationOf library enactInsurersFromCA_12832Code enactInsurersFromCA_12832Plan
      .enactInsurersFromCA_12832 .enactInsurersFromCA_12832 enactInsurersFromCA_12832_every_paragraph (.readCA_13170 ((.equalization, true)))
  | .readCA_13221 => interpretationOf library enactInsurersFromCA_12832Code enactInsurersFromCA_12832Plan
      .enactInsurersFromCA_12832 .enactInsurersFromCA_12832 enactInsurersFromCA_12832_every_paragraph (.readCA_13221 ((125, (125, 125))))
  | .readUS_4374 => interpretationOf library enactInsurersFromCA_12832Code enactInsurersFromCA_12832Plan
      .enactInsurersFromCA_12832 .enactInsurersFromCA_12832 enactInsurersFromCA_12832_every_paragraph (.readUS_4374 ((true, false)))
  | .readCA_12205 => interpretationOf library enactInsurersFromCA_12832Code enactInsurersFromCA_12832Plan
      .enactInsurersFromCA_12832 .enactInsurersFromCA_12832 enactInsurersFromCA_12832_every_paragraph (.readCA_12205 ((125, 125)))
  | .readCA_17230 => interpretationOf library enactInterestCode enactInterestPlan
      .enactInterest .enactInterest enactInterest_every_paragraph (.readCA_17230 ((true, 125)))
  | .readUS_6688 => interpretationOf library enactInternationalCode enactInternationalPlan
      .enactInternational .enactInternational enactInternational_every_paragraph ((let (x1,x2,x3) : Bool × Bool × Nat := (true, (true, 125)); .readUS_6688 x1 x2 x3))
  | .readCA_6006_1 => interpretationOf library enactLeasesCode enactLeasesPlan
      .enactLeases .enactLeases enactLeases_every_paragraph (.readCA_6006_1 (⟨true, true, true, true⟩))
  | .readCA_6010_1 => interpretationOf library enactLeasesCode enactLeasesPlan
      .enactLeases .enactLeases enactLeases_every_paragraph (.readCA_6010_1 (⟨true, true, true, true⟩))
  | .readCA_6367 => interpretationOf library enactLeasesCode enactLeasesPlan
      .enactLeases .enactLeases enactLeases_every_paragraph (.readCA_6367 ((.other, ⟨false, false, (.some ⟨true, false⟩), false, false⟩)))
  | .readCA_6390 => interpretationOf library enactLeasesCode enactLeasesPlan
      .enactLeases .enactLeases enactLeases_every_paragraph (.readCA_6390 ((true, true)))
  | .readCA_13401 => interpretationOf library enactLegacyCode enactLegacyPlan
      .enactLegacy .enactLegacy enactLegacy_every_paragraph (.readCA_13401 ((true, false)))
  | .readCA_13403 => interpretationOf library enactLegacyCode enactLegacyPlan
      .enactLegacy .enactLegacy enactLegacy_every_paragraph ((let (x1,x2,x3) : Bool × Bool × Bool := (true, (true, true)); .readCA_13403 x1 x2 x3))
  | .readCA_13404 => interpretationOf library enactLegacyCode enactLegacyPlan
      .enactLegacy .enactLegacy enactLegacy_every_paragraph (.readCA_13404 (⟨true, true, true, true⟩))
  | .readCA_13405 => interpretationOf library enactLegacyCode enactLegacyPlan
      .enactLegacy .enactLegacy enactLegacy_every_paragraph (.readCA_13405 (⟨true, true, true, true⟩))
  | .readCA_13406 => interpretationOf library enactLegacyCode enactLegacyPlan
      .enactLegacy .enactLegacy enactLegacy_every_paragraph (.readCA_13406 (⟨true, true, true, true⟩))
  | .readCA_13407 => interpretationOf library enactLegacyCode enactLegacyPlan
      .enactLegacy .enactLegacy enactLegacy_every_paragraph (.readCA_13407 (⟨true, true, true, true⟩))
  | .readCA_13408 => interpretationOf library enactLegacyCode enactLegacyPlan
      .enactLegacy .enactLegacy enactLegacy_every_paragraph (.readCA_13408 (⟨true, true, true, true⟩))
  | .readCA_13409 => interpretationOf library enactLegacyCode enactLegacyPlan
      .enactLegacy .enactLegacy enactLegacy_every_paragraph (.readCA_13409 (((.cons 125 []), (.cons ⟨true, true, true, none, 125, 125, 125, 125⟩ []))))
  | .readCA_13410 => interpretationOf library enactLegacyCode enactLegacyPlan
      .enactLegacy .enactLegacy enactLegacy_every_paragraph (.readCA_13410 ((125, (.cons 125 []))))
  | .readCA_13503 => interpretationOf library enactLegacyCode enactLegacyPlan
      .enactLegacy .enactLegacy enactLegacy_every_paragraph ((let (x1,x2) : Bool × TaxLaw.Legacy.NewTax := (true, ⟨⟨2025, 5, 15⟩, 125, 125, 125⟩); .readCA_13503 x1 x2))
  | .readCA_13504 => interpretationOf library enactLegacyCode enactLegacyPlan
      .enactLegacy .enactLegacy enactLegacy_every_paragraph ((let (x1,x2) : Bool × TaxLaw.Legacy.NewTax := (true, ⟨⟨2025, 5, 15⟩, 125, 125, 125⟩); .readCA_13504 x1 x2))
  | .readCA_13510 => interpretationOf library enactLegacyCode enactLegacyPlan
      .enactLegacy .enactLegacy enactLegacy_every_paragraph ((let (x1,x2,x3,x4) : TaxLaw.Legacy.Return × Nat × Bool × Bool := (⟨⟨2000, 4, 28⟩, true, true, ⟨2026, 12, 31⟩, (.some ⟨2025, 9, 1⟩), 1⟩, (100, (true, true))); .readCA_13510 x1 x2 x3 x4))
  | .readCA_13518 => interpretationOf library enactLegacyCode enactLegacyPlan
      .enactLegacy .enactLegacy enactLegacy_every_paragraph (.readCA_13518 (⟨⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, true, true, 125⟩))
  | .readCA_13519 => interpretationOf library enactLegacyCode enactLegacyPlan
      .enactLegacy .enactLegacy enactLegacy_every_paragraph (.readCA_13519 ((⟨⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, none, false, none, none, ⟨2025, 5, 15⟩, 125, 125⟩, (125, 125))))
  | .readCA_13520 => interpretationOf library enactLegacyCode enactLegacyPlan
      .enactLegacy .enactLegacy enactLegacy_every_paragraph (.readCA_13520 (⟨⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, true, true, 125⟩))
  | .readCA_13532 => interpretationOf library enactLegacyCode enactLegacyPlan
      .enactLegacy .enactLegacy enactLegacy_every_paragraph ((let (x1,x2) : TaxLaw.Date × Nat := (⟨2025, 5, 15⟩, 125); .readCA_13532 x1 x2))
  | .readCA_13551 => interpretationOf library enactLegacyCode enactLegacyPlan
      .enactLegacy .enactLegacy enactLegacy_every_paragraph (.readCA_13551 ((125, (125, (125, 125)))))
  | .readCA_13555 => interpretationOf library enactLegacyCode enactLegacyPlan
      .enactLegacy .enactLegacy enactLegacy_every_paragraph ((let (x1,x2,x3) : Nat × Bool × Bool := (125, (true, true)); .readCA_13555 x1 x2 x3))
  | .readCA_13557 => interpretationOf library enactLegacyCode enactLegacyPlan
      .enactLegacy .enactLegacy enactLegacy_every_paragraph (.readCA_13557 ((true, (true, none))))
  | .readCA_13617 => interpretationOf library enactLegacyCode enactLegacyPlan
      .enactLegacy .enactLegacy enactLegacy_every_paragraph ((let (x1,x2,x3,x4) : Bool × Nat × Nat × Nat := (true, (125, (125, 125))); .readCA_13617 x1 x2 x3 x4))
  | .readCA_13621 => interpretationOf library enactLegacyCode enactLegacyPlan
      .enactLegacy .enactLegacy enactLegacy_every_paragraph ((let (x1,x2,x3) : Bool × Bool × Bool := (true, (true, true)); .readCA_13621 x1 x2 x3))
  | .readCA_13681 => interpretationOf library enactLegacyCode enactLegacyPlan
      .enactLegacy .enactLegacy enactLegacy_every_paragraph ((let (x1,x2) : Bool × Nat := (true, 125); .readCA_13681 x1 x2))
  | .readCA_13682 => interpretationOf library enactLegacyCode enactLegacyPlan
      .enactLegacy .enactLegacy enactLegacy_every_paragraph (.readCA_13682 ((true, true)))
  | .readCA_13684 => interpretationOf library enactLegacyCode enactLegacyPlan
      .enactLegacy .enactLegacy enactLegacy_every_paragraph ((let (x1,x2) : Bool × List Nat := (true, (.cons 125 [])); .readCA_13684 x1 x2))
  | .readCA_13801 => interpretationOf library enactLegacyCode enactLegacyPlan
      .enactLegacy .enactLegacy enactLegacy_every_paragraph ((let (x1,x2,x3,x4) : Bool × Nat × Nat × Nat := (true, (125, (125, 125))); .readCA_13801 x1 x2 x3 x4))
  | .readCA_13810_1 => interpretationOf library enactLegacyCode enactLegacyPlan
      .enactLegacy .enactLegacy enactLegacy_every_paragraph (.readCA_13810_1 (.state))
  | .readCA_13810_4 => interpretationOf library enactLegacyCode enactLegacyPlan
      .enactLegacy .enactLegacy enactLegacy_every_paragraph (.readCA_13810_4 ((⟨true, 125, true, true⟩, ⟨2025, 5, 15⟩)))
  | .readCA_13820_10 => interpretationOf library enactLegacyCode enactLegacyPlan
      .enactLegacy .enactLegacy enactLegacy_every_paragraph (.readCA_13820_10 (.state))
  | .readCA_13820_13 => interpretationOf library enactLegacyFromCA_13820_13Code enactLegacyFromCA_13820_13Plan
      .enactLegacyFromCA_13820_13 .enactLegacyFromCA_13820_13 enactLegacyFromCA_13820_13_every_paragraph (.readCA_13820_13 ((⟨true, 125, true, true⟩, ⟨2025, 5, 15⟩)))
  | .readCA_13820_1 => interpretationOf library enactLegacyFromCA_13820_13Code enactLegacyFromCA_13820_13Plan
      .enactLegacyFromCA_13820_13 .enactLegacyFromCA_13820_13 enactLegacyFromCA_13820_13_every_paragraph (.readCA_13820_1 ((⟨⟨true, 125, true, true⟩, true, 125, 125⟩, true)))
  | .readCA_13820_2 => interpretationOf library enactLegacyFromCA_13820_13Code enactLegacyFromCA_13820_13Plan
      .enactLegacyFromCA_13820_13 .enactLegacyFromCA_13820_13 enactLegacyFromCA_13820_13_every_paragraph (.readCA_13820_2 ((true, ⟨true, false, true, true⟩)))
  | .readCA_13820_3 => interpretationOf library enactLegacyFromCA_13820_13Code enactLegacyFromCA_13820_13Plan
      .enactLegacyFromCA_13820_13 .enactLegacyFromCA_13820_13 enactLegacyFromCA_13820_13_every_paragraph ((let (x1,x2) : TaxLaw.Legacy.Panel × Bool := (⟨⟨true, 125, true, true⟩, true, 125, 125⟩, true); .readCA_13820_3 x1 x2))
  | .readCA_13820_4 => interpretationOf library enactLegacyFromCA_13820_13Code enactLegacyFromCA_13820_13Plan
      .enactLegacyFromCA_13820_13 .enactLegacyFromCA_13820_13 enactLegacyFromCA_13820_13_every_paragraph ((let (x1,x2) : TaxLaw.Legacy.Panel × Bool := (⟨⟨true, 125, true, true⟩, true, 125, 125⟩, true); .readCA_13820_4 x1 x2))
  | .readCA_13820_5 => interpretationOf library enactLegacyFromCA_13820_13Code enactLegacyFromCA_13820_13Plan
      .enactLegacyFromCA_13820_13 .enactLegacyFromCA_13820_13 enactLegacyFromCA_13820_13_every_paragraph (.readCA_13820_5 ((true, 125)))
  | .readCA_13820_6 => interpretationOf library enactLegacyFromCA_13820_13Code enactLegacyFromCA_13820_13Plan
      .enactLegacyFromCA_13820_13 .enactLegacyFromCA_13820_13 enactLegacyFromCA_13820_13_every_paragraph (.readCA_13820_6 ((true, (125, (125, (125, (125, 125)))))))
  | .readCA_13820_8 => interpretationOf library enactLegacyFromCA_13820_13Code enactLegacyFromCA_13820_13Plan
      .enactLegacyFromCA_13820_13 .enactLegacyFromCA_13820_13 enactLegacyFromCA_13820_13_every_paragraph (.readCA_13820_8 ((true, true)))
  | .readCA_13830_10 => interpretationOf library enactLegacyFromCA_13820_13Code enactLegacyFromCA_13820_13Plan
      .enactLegacyFromCA_13820_13 .enactLegacyFromCA_13820_13 enactLegacyFromCA_13820_13_every_paragraph (.readCA_13830_10 ((true, 125)))
  | .readCA_13830_11 => interpretationOf library enactLegacyFromCA_13820_13Code enactLegacyFromCA_13820_13Plan
      .enactLegacyFromCA_13820_13 .enactLegacyFromCA_13820_13 enactLegacyFromCA_13820_13_every_paragraph ((let (x1,x2) : Bool × TaxLaw.Legacy.Compromise := (true, ⟨⟨true, 1, true, true⟩, true, 1, (.cons 1 []), none, none, 1⟩); .readCA_13830_11 x1 x2))
  | .readCA_13830_12 => interpretationOf library enactLegacyFromCA_13820_13Code enactLegacyFromCA_13820_13Plan
      .enactLegacyFromCA_13820_13 .enactLegacyFromCA_13820_13 enactLegacyFromCA_13820_13_every_paragraph (.readCA_13830_12 ((true, (125, (125, (125, (125, 125)))))))
  | .readCA_13830_2 => interpretationOf library enactLegacyFromCA_13820_13Code enactLegacyFromCA_13820_13Plan
      .enactLegacyFromCA_13820_13 .enactLegacyFromCA_13820_13 enactLegacyFromCA_13820_13_every_paragraph (.readCA_13830_2 ((⟨⟨true, 1, true, true⟩, true, none, 92, none, ⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, true, true, none, none⟩, ⟨⟨true, 1, true, true⟩, true, 1, (.cons 1 []), none, none, 1⟩)))
  | .readCA_13830_5 => interpretationOf library enactLegacyFromCA_13820_13Code enactLegacyFromCA_13820_13Plan
      .enactLegacyFromCA_13820_13 .enactLegacyFromCA_13820_13 enactLegacyFromCA_13820_13_every_paragraph (.readCA_13830_5 (⟨true, true, true, true, true⟩))
  | .readCA_13830_6 => interpretationOf library enactLegacyFromCA_13820_13Code enactLegacyFromCA_13820_13Plan
      .enactLegacyFromCA_13820_13 .enactLegacyFromCA_13820_13 enactLegacyFromCA_13820_13_every_paragraph (.readCA_13830_6 ((true, ⟨true, false, true, true⟩)))
  | .readCA_13830_9 => interpretationOf library enactLegacyFromCA_13820_13Code enactLegacyFromCA_13820_13Plan
      .enactLegacyFromCA_13820_13 .enactLegacyFromCA_13820_13 enactLegacyFromCA_13820_13_every_paragraph (.readCA_13830_9 ((true, true)))
  | .readCA_14010 => interpretationOf library enactLegacyFromCA_13820_13Code enactLegacyFromCA_13820_13Plan
      .enactLegacyFromCA_13820_13 .enactLegacyFromCA_13820_13 enactLegacyFromCA_13820_13_every_paragraph (.readCA_14010 ((.retrial, (true, false))))
  | .readCA_14011 => interpretationOf library enactLegacyFromCA_13820_13Code enactLegacyFromCA_13820_13Plan
      .enactLegacyFromCA_13820_13 .enactLegacyFromCA_13820_13 enactLegacyFromCA_13820_13_every_paragraph (.readCA_14011 ((true, true)))
  | .readCA_14012 => interpretationOf library enactLegacyFromCA_13820_13Code enactLegacyFromCA_13820_13Plan
      .enactLegacyFromCA_13820_13 .enactLegacyFromCA_13820_13 enactLegacyFromCA_13820_13_every_paragraph (.readCA_14012 ((.commencement, true)))
  | .readCA_14013 => interpretationOf library enactLegacyFromCA_13820_13Code enactLegacyFromCA_13820_13Plan
      .enactLegacyFromCA_13820_13 .enactLegacyFromCA_13820_13 enactLegacyFromCA_13820_13_every_paragraph ((let (x1,x2,x3) : Bool × Bool × Bool := (true, (true, true)); .readCA_14013 x1 x2 x3))
  | .readCA_14204 => interpretationOf library enactLegacyFromCA_13820_13Code enactLegacyFromCA_13820_13Plan
      .enactLegacyFromCA_13820_13 .enactLegacyFromCA_13820_13 enactLegacyFromCA_13820_13_every_paragraph ((let (x1,x2,x3) : Bool × Bool × Nat := (true, (true, 125)); .readCA_14204 x1 x2 x3))
  | .readCA_14205 => interpretationOf library enactLegacyFromCA_13820_13Code enactLegacyFromCA_13820_13Plan
      .enactLegacyFromCA_13820_13 .enactLegacyFromCA_13820_13 enactLegacyFromCA_13820_13_every_paragraph (.readCA_14205 ((true, true)))
  | .readCA_14206 => interpretationOf library enactLegacyFromCA_13820_13Code enactLegacyFromCA_13820_13Plan
      .enactLegacyFromCA_13820_13 .enactLegacyFromCA_13820_13 enactLegacyFromCA_13820_13_every_paragraph ((let (x1,x2,x3) : Bool × Nat × Nat := (true, (125, 125)); .readCA_14206 x1 x2 x3))
  | .readCA_14252 => interpretationOf library enactLegacyFromCA_13820_13Code enactLegacyFromCA_13820_13Plan
      .enactLegacyFromCA_13820_13 .enactLegacyFromCA_13820_13 enactLegacyFromCA_13820_13_every_paragraph (.readCA_14252 (⟨true, true, true, true, true, true⟩))
  | .readCA_14301 => interpretationOf library enactLegacyFromCA_13820_13Code enactLegacyFromCA_13820_13Plan
      .enactLegacyFromCA_13820_13 .enactLegacyFromCA_13820_13 enactLegacyFromCA_13820_13_every_paragraph ((let (x1,x2) : Bool × Nat := (true, 125); .readCA_14301 x1 x2))
  | .readCA_16703 => interpretationOf library enactLegacyFromCA_13820_13Code enactLegacyFromCA_13820_13Plan
      .enactLegacyFromCA_13820_13 .enactLegacyFromCA_13820_13 enactLegacyFromCA_13820_13_every_paragraph (.readCA_16703 ((true, none)))
  | .readCA_16704 => interpretationOf library enactLegacyFromCA_13820_13Code enactLegacyFromCA_13820_13Plan
      .enactLegacyFromCA_13820_13 .enactLegacyFromCA_13820_13 enactLegacyFromCA_13820_13_every_paragraph (.readCA_16704 ((125, 125)))
  | .readCA_16722 => interpretationOf library enactLegacyFromCA_13820_13Code enactLegacyFromCA_13820_13Plan
      .enactLegacyFromCA_13820_13 .enactLegacyFromCA_13820_13 enactLegacyFromCA_13820_13_every_paragraph ((let (x1,x2,x3) : Bool × Nat × Nat := (true, (2, 3)); .readCA_16722 x1 x2 x3))
  | .readCA_16732 => interpretationOf library enactLegacyFromCA_13820_13Code enactLegacyFromCA_13820_13Plan
      .enactLegacyFromCA_13820_13 .enactLegacyFromCA_13820_13 enactLegacyFromCA_13820_13_every_paragraph (.readCA_16732 (⟨⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, true, true, 125⟩))

def catalog : List Code := [
  .readCA_36006, .readCA_36011, .readCA_36032, .readCA_36033, .readCA_36035,
  .readCA_36037, .readCA_36042, .readUS_5822, .readUS_5843, .readUS_5847,
  .readUS_5849, .readCA_24355_5, .readCA_24364, .readCA_24373, .readCA_17057_5,
  .readCA_23610_4, .readCA_12004, .readCA_12006, .readCA_12007, .readCA_12008,
  .readCA_12103, .readCA_12107, .readCA_12203, .readCA_12255, .readCA_12256,
  .readCA_12281, .readCA_12287, .readCA_12289, .readCA_12306, .readCA_12414,
  .readCA_12425, .readCA_12426, .readCA_12430, .readCA_12432, .readCA_12492,
  .readCA_12633, .readCA_12634, .readCA_12635, .readCA_12637, .readCA_12676,
  .readCA_12677, .readCA_12678, .readCA_12680, .readCA_12691, .readCA_12832,
  .readCA_12980, .readCA_12981, .readCA_12982, .readCA_12983_5, .readCA_13105,
  .readCA_13107, .readCA_13153, .readCA_13170, .readCA_13221, .readUS_4374,
  .readCA_12205, .readCA_17230, .readUS_6688, .readCA_6006_1, .readCA_6010_1,
  .readCA_6367, .readCA_6390, .readCA_13401, .readCA_13403, .readCA_13404,
  .readCA_13405, .readCA_13406, .readCA_13407, .readCA_13408, .readCA_13409,
  .readCA_13410, .readCA_13503, .readCA_13504, .readCA_13510, .readCA_13518,
  .readCA_13519, .readCA_13520, .readCA_13532, .readCA_13551, .readCA_13555,
  .readCA_13557, .readCA_13617, .readCA_13621, .readCA_13681, .readCA_13682,
  .readCA_13684, .readCA_13801, .readCA_13810_1, .readCA_13810_4, .readCA_13820_10,
  .readCA_13820_13, .readCA_13820_1, .readCA_13820_2, .readCA_13820_3, .readCA_13820_4,
  .readCA_13820_5, .readCA_13820_6, .readCA_13820_8, .readCA_13830_10, .readCA_13830_11,
  .readCA_13830_12, .readCA_13830_2, .readCA_13830_5, .readCA_13830_6, .readCA_13830_9,
  .readCA_14010, .readCA_14011, .readCA_14012, .readCA_14013, .readCA_14204,
  .readCA_14205, .readCA_14206, .readCA_14252, .readCA_14301, .readCA_16703,
  .readCA_16704, .readCA_16722, .readCA_16732]
end TaxLaw.SectionDecisionsEnactHistoricalLeviesLaw
