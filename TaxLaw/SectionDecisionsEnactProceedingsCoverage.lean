import TaxLaw.SectionDecisionsEnactProceedingsRules
namespace TaxLaw.SectionDecisionsEnactProceedingsLaw
open Lean
open TaxLaw.SectionDecisionsLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def enactProceedingsCode : EnactProceedingsInput → Code
  | .readCA_19542 .. => .readCA_19542
  | .readCA_19708 .. => .readCA_19708
  | .readCA_19709 .. => .readCA_19709
  | .readCA_19710 .. => .readCA_19710
  | .readCA_19711 .. => .readCA_19711
  | .readCA_19714 .. => .readCA_19714
  | .readUS_7202 .. => .readUS_7202
  | .readUS_7207 .. => .readUS_7207
  | .readUS_7209 .. => .readUS_7209
  | .readUS_7210 .. => .readUS_7210
  | .readUS_7231 .. => .readUS_7231
  | .readUS_7232 .. => .readUS_7232
  | .readUS_7270 .. => .readUS_7270
  | .readUS_7273 .. => .readUS_7273
  | .readUS_7302 .. => .readUS_7302
  | .readUS_7401 .. => .readUS_7401
  | .readUS_7424 .. => .readUS_7424
  | .readUS_7441 .. => .readUS_7441
  | .readUS_7446 .. => .readUS_7446
  | .readUS_7452 .. => .readUS_7452
  | .readUS_7455 .. => .readUS_7455
  | .readUS_7464 .. => .readUS_7464
  | .readUS_7473 .. => .readUS_7473

theorem enactProceedings_every_paragraph (x : EnactProceedingsInput) :
    coveredRows (enactProceedingsPlan x) (enactProceedingsCode x).words ∧
    consequence ⟨enactProceedingsCode x,some true,.enactProceedings x⟩ = .effect (.enactProceedings (decidePlan (enactProceedingsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactProductsCode : EnactProductsInput → Code
  | .readCA_6351 .. => .readCA_6351
  | .readCA_6363_9 .. => .readCA_6363_9

theorem enactProducts_every_paragraph (x : EnactProductsInput) :
    coveredRows (enactProductsPlan x) (enactProductsCode x).words ∧
    consequence ⟨enactProductsCode x,some true,.enactProducts x⟩ = .effect (.enactProducts (decidePlan (enactProductsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactRailcarsCode : EnactRailcarsInput → Code
  | .readCA_11201 .. => .readCA_11201
  | .readCA_11251 .. => .readCA_11251
  | .readCA_11293 .. => .readCA_11293
  | .readCA_11401 .. => .readCA_11401
  | .readCA_11404 .. => .readCA_11404
  | .readCA_11405 .. => .readCA_11405
  | .readCA_11406 .. => .readCA_11406
  | .readCA_11701 .. => .readCA_11701

theorem enactRailcars_every_paragraph (x : EnactRailcarsInput) :
    coveredRows (enactRailcarsPlan x) (enactRailcarsCode x).words ∧
    consequence ⟨enactRailcarsCode x,some true,.enactRailcars x⟩ = .effect (.enactRailcars (decidePlan (enactRailcarsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactReciprocalCode : EnactReciprocalInput → Code
  | .readCA_18007 .. => .readCA_18007
  | .readCA_18008 .. => .readCA_18008
  | .readCA_18009 .. => .readCA_18009

theorem enactReciprocal_every_paragraph (x : EnactReciprocalInput) :
    coveredRows (enactReciprocalPlan x) (enactReciprocalCode x).words ∧
    consequence ⟨enactReciprocalCode x,some true,.enactReciprocal x⟩ = .effect (.enactReciprocal (decidePlan (enactReciprocalPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactRecoveryCode : EnactRecoveryInput → Code
  | .readCA_17131_10 .. => .readCA_17131_10
  | .readCA_17131_11 .. => .readCA_17131_11
  | .readCA_17158_4 .. => .readCA_17158_4

theorem enactRecovery_every_paragraph (x : EnactRecoveryInput) :
    coveredRows (enactRecoveryPlan x) (enactRecoveryCode x).words ∧
    consequence ⟨enactRecoveryCode x,some true,.enactRecovery x⟩ = .effect (.enactRecovery (decidePlan (enactRecoveryPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactRedressCode : EnactRedressInput → Code
  | .readCA_17135 .. => .readCA_17135

theorem enactRedress_every_paragraph (x : EnactRedressInput) :
    coveredRows (enactRedressPlan x) (enactRedressCode x).words ∧
    consequence ⟨enactRedressCode x,some true,.enactRedress x⟩ = .effect (.enactRedress (decidePlan (enactRedressPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactRegistrationCode : EnactRegistrationInput → Code
  | .readCA_6291 .. => .readCA_6291

theorem enactRegistration_every_paragraph (x : EnactRegistrationInput) :
    coveredRows (enactRegistrationPlan x) (enactRegistrationCode x).words ∧
    consequence ⟨enactRegistrationCode x,some true,.enactRegistration x⟩ = .effect (.enactRegistration (decidePlan (enactRegistrationPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactReliefCode : EnactReliefInput → Code
  | .readCA_205_1 .. => .readCA_205_1

theorem enactRelief_every_paragraph (x : EnactReliefInput) :
    coveredRows (enactReliefPlan x) (enactReliefCode x).words ∧
    consequence ⟨enactReliefCode x,some true,.enactRelief x⟩ = .effect (.enactRelief (decidePlan (enactReliefPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactResidencyCode : EnactResidencyInput → Code
  | .readCA_17015 .. => .readCA_17015

theorem enactResidency_every_paragraph (x : EnactResidencyInput) :
    coveredRows (enactResidencyPlan x) (enactResidencyCode x).words ∧
    consequence ⟨enactResidencyCode x,some true,.enactResidency x⟩ = .effect (.enactResidency (decidePlan (enactResidencyPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactResourceFeeCode : EnactResourceFeeInput → Code
  | .readCA_46001 .. => .readCA_46001
  | .readCA_46002 .. => .readCA_46002
  | .readCA_46003 .. => .readCA_46003
  | .readCA_46006 .. => .readCA_46006
  | .readCA_46009 .. => .readCA_46009
  | .readCA_46051 .. => .readCA_46051
  | .readCA_46052 .. => .readCA_46052
  | .readCA_47015 .. => .readCA_47015
  | .readCA_47060 .. => .readCA_47060
  | .readCA_50101 .. => .readCA_50101
  | .readCA_50102 .. => .readCA_50102
  | .readCA_50103 .. => .readCA_50103
  | .readCA_50106 .. => .readCA_50106
  | .readCA_50107 .. => .readCA_50107
  | .readCA_50152 .. => .readCA_50152
  | .readCA_50157 .. => .readCA_50157

theorem enactResourceFee_every_paragraph (x : EnactResourceFeeInput) :
    coveredRows (enactResourceFeePlan x) (enactResourceFeeCode x).words ∧
    consequence ⟨enactResourceFeeCode x,some true,.enactResourceFee x⟩ = .effect (.enactResourceFee (decidePlan (enactResourceFeePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactRestrictedLandCode : EnactRestrictedLandInput → Code
  | .readCA_432 .. => .readCA_432

theorem enactRestrictedLand_every_paragraph (x : EnactRestrictedLandInput) :
    coveredRows (enactRestrictedLandPlan x) (enactRestrictedLandCode x).words ∧
    consequence ⟨enactRestrictedLandCode x,some true,.enactRestrictedLand x⟩ = .effect (.enactRestrictedLand (decidePlan (enactRestrictedLandPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactRetailExciseCode : EnactRetailExciseInput → Code
  | .readCA_34017 .. => .readCA_34017
  | .readCA_34019_5 .. => .readCA_34019_5
  | .readCA_34020 .. => .readCA_34020

theorem enactRetailExcise_every_paragraph (x : EnactRetailExciseInput) :
    coveredRows (enactRetailExcisePlan x) (enactRetailExciseCode x).words ∧
    consequence ⟨enactRetailExciseCode x,some true,.enactRetailExcise x⟩ = .effect (.enactRetailExcise (decidePlan (enactRetailExcisePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactReturnsDataCode : EnactReturnsDataInput → Code
  | .readUS_6021 .. => .readUS_6021
  | .readUS_6036 .. => .readUS_6036

theorem enactReturnsData_every_paragraph (x : EnactReturnsDataInput) :
    coveredRows (enactReturnsDataPlan x) (enactReturnsDataCode x).words ∧
    consequence ⟨enactReturnsDataCode x,some true,.enactReturnsData x⟩ = .effect (.enactReturnsData (decidePlan (enactReturnsDataPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactRollRepairCode : EnactRollRepairInput → Code
  | .readCA_4801 .. => .readCA_4801
  | .readCA_4802 .. => .readCA_4802
  | .readCA_4834 .. => .readCA_4834
  | .readCA_4912 .. => .readCA_4912
  | .readCA_4915 .. => .readCA_4915
  | .readCA_4916 .. => .readCA_4916
  | .readCA_4921 .. => .readCA_4921
  | .readCA_4924 .. => .readCA_4924
  | .readCA_4925 .. => .readCA_4925
  | .readCA_5088 .. => .readCA_5088

theorem enactRollRepair_every_paragraph (x : EnactRollRepairInput) :
    coveredRows (enactRollRepairPlan x) (enactRollRepairCode x).words ∧
    consequence ⟨enactRollRepairCode x,some true,.enactRollRepair x⟩ = .effect (.enactRollRepair (decidePlan (enactRollRepairPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactSALTCode : EnactSALTInput → Code
  | .readCA_17139_5 .. => .readCA_17139_5

theorem enactSALT_every_paragraph (x : EnactSALTInput) :
    coveredRows (enactSALTPlan x) (enactSALTCode x).words ∧
    consequence ⟨enactSALTCode x,some true,.enactSALT x⟩ = .effect (.enactSALT (decidePlan (enactSALTPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactSaleProceedsCode : EnactSaleProceedsInput → Code
  | .readCA_4501 .. => .readCA_4501
  | .readCA_4526 .. => .readCA_4526
  | .readCA_4653_4 .. => .readCA_4653_4
  | .readCA_4653_6 .. => .readCA_4653_6
  | .readCA_4655_2 .. => .readCA_4655_2
  | .readCA_4656_2 .. => .readCA_4656_2
  | .readCA_4656_3 .. => .readCA_4656_3
  | .readCA_4658_2 .. => .readCA_4658_2
  | .readCA_4673 .. => .readCA_4673
  | .readCA_4707 .. => .readCA_4707
  | .readCA_4713 .. => .readCA_4713

theorem enactSaleProceeds_every_paragraph (x : EnactSaleProceedsInput) :
    coveredRows (enactSaleProceedsPlan x) (enactSaleProceedsCode x).words ∧
    consequence ⟨enactSaleProceedsCode x,some true,.enactSaleProceeds x⟩ = .effect (.enactSaleProceeds (decidePlan (enactSaleProceedsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactSalesActCode : EnactSalesActInput → Code
  | .readCA_6051_3 .. => .readCA_6051_3
  | .readCA_6092_1 .. => .readCA_6092_1
  | .readCA_6095 .. => .readCA_6095
  | .readCA_6201_3 .. => .readCA_6201_3
  | .readCA_6202_5 .. => .readCA_6202_5
  | .readCA_6245 .. => .readCA_6245

theorem enactSalesAct_every_paragraph (x : EnactSalesActInput) :
    coveredRows (enactSalesActPlan x) (enactSalesActCode x).words ∧
    consequence ⟨enactSalesActCode x,some true,.enactSalesAct x⟩ = .effect (.enactSalesAct (decidePlan (enactSalesActPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .readCA_19542 => interpretationOf library enactProceedingsCode enactProceedingsPlan
      .enactProceedings .enactProceedings enactProceedings_every_paragraph (.readCA_19542 (⟨true, false, true, true⟩))
  | .readCA_19708 => interpretationOf library enactProceedingsCode enactProceedingsPlan
      .enactProceedings .enactProceedings enactProceedings_every_paragraph (.readCA_19708 (⟨true, true, true⟩))
  | .readCA_19709 => interpretationOf library enactProceedingsCode enactProceedingsPlan
      .enactProceedings .enactProceedings enactProceedings_every_paragraph (.readCA_19709 (⟨true, true, true⟩))
  | .readCA_19710 => interpretationOf library enactProceedingsCode enactProceedingsPlan
      .enactProceedings .enactProceedings enactProceedings_every_paragraph ((let (x1,x2,x3) : TaxLaw.Date × TaxLaw.Date × Bool := (⟨1980, 7, 8⟩, (⟨2026, 12, 31⟩, true)); .readCA_19710 x1 x2 x3))
  | .readCA_19711 => interpretationOf library enactProceedingsCode enactProceedingsPlan
      .enactProceedings .enactProceedings enactProceedings_every_paragraph (.readCA_19711 ((true, (true, true))))
  | .readCA_19714 => interpretationOf library enactProceedingsCode enactProceedingsPlan
      .enactProceedings .enactProceedings enactProceedings_every_paragraph ((let (x1,x2,x3) : Bool × Bool × Bool := (true, (true, true)); .readCA_19714 x1 x2 x3))
  | .readUS_7202 => interpretationOf library enactProceedingsCode enactProceedingsPlan
      .enactProceedings .enactProceedings enactProceedings_every_paragraph (.readUS_7202 (⟨true, true, true⟩))
  | .readUS_7207 => interpretationOf library enactProceedingsCode enactProceedingsPlan
      .enactProceedings .enactProceedings enactProceedings_every_paragraph ((let (x1,x2,x3) : Bool × Bool × Bool := (true, (true, true)); .readUS_7207 x1 x2 x3))
  | .readUS_7209 => interpretationOf library enactProceedingsCode enactProceedingsPlan
      .enactProceedings .enactProceedings enactProceedings_every_paragraph ((let (x1,x2) : Bool × Bool := (true, false); .readUS_7209 x1 x2))
  | .readUS_7210 => interpretationOf library enactProceedingsCode enactProceedingsPlan
      .enactProceedings .enactProceedings enactProceedings_every_paragraph ((let (x1,x2) : Bool × Bool := (true, true); .readUS_7210 x1 x2))
  | .readUS_7231 => interpretationOf library enactProceedingsCode enactProceedingsPlan
      .enactProceedings .enactProceedings enactProceedings_every_paragraph ((let (x1,x2,x3) : Bool × Bool × Bool := (true, (false, true)); .readUS_7231 x1 x2 x3))
  | .readUS_7232 => interpretationOf library enactProceedingsCode enactProceedingsPlan
      .enactProceedings .enactProceedings enactProceedings_every_paragraph ((let (x1,x2,x3) : Bool × Bool × Bool := (true, (true, true)); .readUS_7232 x1 x2 x3))
  | .readUS_7270 => interpretationOf library enactProceedingsCode enactProceedingsPlan
      .enactProceedings .enactProceedings enactProceedings_every_paragraph ((let (x1,x2,x3) : Bool × Bool × Nat := (true, (true, 125)); .readUS_7270 x1 x2 x3))
  | .readUS_7273 => interpretationOf library enactProceedingsCode enactProceedingsPlan
      .enactProceedings .enactProceedings enactProceedings_every_paragraph (.readUS_7273 ((125, (true, true))))
  | .readUS_7302 => interpretationOf library enactProceedingsCode enactProceedingsPlan
      .enactProceedings .enactProceedings enactProceedings_every_paragraph ((let (x1,x2) : Bool × Bool := (true, true); .readUS_7302 x1 x2))
  | .readUS_7401 => interpretationOf library enactProceedingsCode enactProceedingsPlan
      .enactProceedings .enactProceedings enactProceedings_every_paragraph (.readUS_7401 (⟨true, true, true, false, true⟩))
  | .readUS_7424 => interpretationOf library enactProceedingsCode enactProceedingsPlan
      .enactProceedings .enactProceedings enactProceedings_every_paragraph ((let (x1,x2) : Bool × Bool := (false, true); .readUS_7424 x1 x2))
  | .readUS_7441 => interpretationOf library enactProceedingsCode enactProceedingsPlan
      .enactProceedings .enactProceedings enactProceedings_every_paragraph (.readUS_7441 (.unit))
  | .readUS_7446 => interpretationOf library enactProceedingsCode enactProceedingsPlan
      .enactProceedings .enactProceedings enactProceedings_every_paragraph (.readUS_7446 (.unit))
  | .readUS_7452 => interpretationOf library enactProceedingsCode enactProceedingsPlan
      .enactProceedings .enactProceedings enactProceedings_every_paragraph (.readUS_7452 (.unit))
  | .readUS_7455 => interpretationOf library enactProceedingsCode enactProceedingsPlan
      .enactProceedings .enactProceedings enactProceedings_every_paragraph ((let (x1,x2) : Bool × Bool := (true, true); .readUS_7455 x1 x2))
  | .readUS_7464 => interpretationOf library enactProceedingsCode enactProceedingsPlan
      .enactProceedings .enactProceedings enactProceedings_every_paragraph ((let (x1,x2) : Bool × Bool := (true, true); .readUS_7464 x1 x2))
  | .readUS_7473 => interpretationOf library enactProceedingsCode enactProceedingsPlan
      .enactProceedings .enactProceedings enactProceedings_every_paragraph (.readUS_7473 (.conference))
  | .readCA_6351 => interpretationOf library enactProductsCode enactProductsPlan
      .enactProducts .enactProducts enactProducts_every_paragraph (.readCA_6351 ((125, 125)))
  | .readCA_6363_9 => interpretationOf library enactProductsCode enactProductsPlan
      .enactProducts .enactProducts enactProducts_every_paragraph (.readCA_6363_9 ((⟨2025, 5, 15⟩, true)))
  | .readCA_11201 => interpretationOf library enactRailcarsCode enactRailcarsPlan
      .enactRailcars .enactRailcars enactRailcars_every_paragraph (.readCA_11201 (true))
  | .readCA_11251 => interpretationOf library enactRailcarsCode enactRailcarsPlan
      .enactRailcars .enactRailcars enactRailcars_every_paragraph ((let (x1,x2) : TaxLaw.Railcars.Car × Bool := (⟨true, true, true, true, true, true⟩, true); .readCA_11251 x1 x2))
  | .readCA_11293 => interpretationOf library enactRailcarsCode enactRailcarsPlan
      .enactRailcars .enactRailcars enactRailcars_every_paragraph ((let (x1,x2,x3) : List TaxLaw.Railcars.Presence × Nat × Nat := ((.cons ⟨92, 92, 125, 92⟩ []), (125, 125)); .readCA_11293 x1 x2 x3))
  | .readCA_11401 => interpretationOf library enactRailcarsCode enactRailcarsPlan
      .enactRailcars .enactRailcars enactRailcars_every_paragraph (.readCA_11401 ({ car := { transportsOnRailInCalifornia := true, railroadOrAmtrakOwner := false, throughOrMileageRailContract := false, partOfRailroadPropertyAssessment := false, privatePassengerOwnerPaysTransportation := false, railroadOrAmtrakLessee := false }, aaClass := "T", capitalizedCostDollars := 125000, acquisitionAge := 0, elapsedYears := 5, single2025ClassSingleCarWholeYearsNoBetterments := true, presence2024 := { californiaDays := 366, daysInRequiredRepairFacilityNotQualified := 100, laborMinutes := 601, substantiatedAdditionalDays := 0 }, confirmedAnnualDayDivisor := 366, reportLateNoAbatement := false }))
  | .readCA_11404 => interpretationOf library enactRailcarsCode enactRailcarsPlan
      .enactRailcars .enactRailcars enactRailcars_every_paragraph ((let (x1,x2) : TaxLaw.Railcars.Calendar × Bool := (⟨2025, true, none, true⟩, true); .readCA_11404 x1 x2))
  | .readCA_11405 => interpretationOf library enactRailcarsCode enactRailcarsPlan
      .enactRailcars .enactRailcars enactRailcars_every_paragraph ((let (x1,x2,x3) : TaxLaw.Railcars.Calendar × TaxLaw.Date × Nat := (⟨2025, true, none, true⟩, (⟨2025, 5, 15⟩, 125)); .readCA_11405 x1 x2 x3))
  | .readCA_11406 => interpretationOf library enactRailcarsCode enactRailcarsPlan
      .enactRailcars .enactRailcars enactRailcars_every_paragraph ((let (x1,x2) : Bool × Bool := (true, true); .readCA_11406 x1 x2))
  | .readCA_11701 => interpretationOf library enactRailcarsCode enactRailcarsPlan
      .enactRailcars .enactRailcars enactRailcars_every_paragraph (.readCA_11701 (true))
  | .readCA_18007 => interpretationOf library enactReciprocalCode enactReciprocalPlan
      .enactReciprocal .enactReciprocal enactReciprocal_every_paragraph (.readCA_18007 (⟨125, 125, 125, true⟩))
  | .readCA_18008 => interpretationOf library enactReciprocalCode enactReciprocalPlan
      .enactReciprocal .enactReciprocal enactReciprocal_every_paragraph (.readCA_18008 (⟨125, 125, 125, true⟩))
  | .readCA_18009 => interpretationOf library enactReciprocalCode enactReciprocalPlan
      .enactReciprocal .enactReciprocal enactReciprocal_every_paragraph (.readCA_18009 ((125, (⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩))))
  | .readCA_17131_10 => interpretationOf library enactRecoveryCode enactRecoveryPlan
      .enactRecovery .enactRecovery enactRecovery_every_paragraph (.readCA_17131_10 ((true, ⟨2025, 5, 15⟩)))
  | .readCA_17131_11 => interpretationOf library enactRecoveryCode enactRecoveryPlan
      .enactRecovery .enactRecovery enactRecovery_every_paragraph (.readCA_17131_11 ((118148, 4)))
  | .readCA_17158_4 => interpretationOf library enactRecoveryCode enactRecoveryPlan
      .enactRecovery .enactRecovery enactRecovery_every_paragraph (.readCA_17158_4 ((114113, 343)))
  | .readCA_17135 => interpretationOf library enactRedressCode enactRedressPlan
      .enactRedress .enactRedress enactRedress_every_paragraph (.readCA_17135 (⟨true, (125, 125)⟩))
  | .readCA_6291 => interpretationOf library enactRegistrationCode enactRegistrationPlan
      .enactRegistration .enactRegistration enactRegistration_every_paragraph (.readCA_6291 (⟨.home, 30⟩))
  | .readCA_205_1 => interpretationOf library enactReliefCode enactReliefPlan
      .enactRelief .enactRelief enactRelief_every_paragraph (.readCA_205_1 ((true, 125)))
  | .readCA_17015 => interpretationOf library enactResidencyCode enactResidencyPlan
      .enactResidency .enactResidency enactResidency_every_paragraph (.readCA_17015 ((.some true)))
  | .readCA_46001 => interpretationOf library enactResourceFeeCode enactResourceFeePlan
      .enactResourceFee .enactResourceFee enactResourceFee_every_paragraph (.readCA_46001 (true))
  | .readCA_46002 => interpretationOf library enactResourceFeeCode enactResourceFeePlan
      .enactResourceFee .enactResourceFee enactResourceFee_every_paragraph (.readCA_46002 (true))
  | .readCA_46003 => interpretationOf library enactResourceFeeCode enactResourceFeePlan
      .enactResourceFee .enactResourceFee enactResourceFee_every_paragraph (.readCA_46003 (true))
  | .readCA_46006 => interpretationOf library enactResourceFeeCode enactResourceFeePlan
      .enactResourceFee .enactResourceFee enactResourceFee_every_paragraph (.readCA_46006 (true))
  | .readCA_46009 => interpretationOf library enactResourceFeeCode enactResourceFeePlan
      .enactResourceFee .enactResourceFee enactResourceFee_every_paragraph (.readCA_46009 (true))
  | .readCA_46051 => interpretationOf library enactResourceFeeCode enactResourceFeePlan
      .enactResourceFee .enactResourceFee enactResourceFee_every_paragraph (.readCA_46051 ({ day := { year := 2025, month := 7, day := 1 }, category := TaxLaw.ResourceFee.Oil.crude, siteInCa := TaxLaw.ResourceFee.Site.refinery, fromOutsideCalifornia := false, watersPresumptionRebutted := false, sameFeePaidOrValidPriorCollectionPresumption := false, usTaxableEvent := true, usPriorFederalTax := false, eligibleUSSpillCreditCents := 0, wholeGallons := 42000, allOtherExemptionsAndSuspensionVerified := true }))
  | .readCA_46052 => interpretationOf library enactResourceFeeCode enactResourceFeePlan
      .enactResourceFee .enactResourceFee enactResourceFee_every_paragraph (.readCA_46052 ({ day := { year := 2025, month := 7, day := 1 }, category := TaxLaw.ResourceFee.Oil.crude, siteInCa := TaxLaw.ResourceFee.Site.refinery, fromOutsideCalifornia := false, watersPresumptionRebutted := false, sameFeePaidOrValidPriorCollectionPresumption := false, usTaxableEvent := true, usPriorFederalTax := false, eligibleUSSpillCreditCents := 0, wholeGallons := 42000, allOtherExemptionsAndSuspensionVerified := true }))
  | .readCA_47015 => interpretationOf library enactResourceFeeCode enactResourceFeePlan
      .enactResourceFee .enactResourceFee enactResourceFee_every_paragraph (.readCA_47015 ((.cons (.lithium, 125) [])))
  | .readCA_47060 => interpretationOf library enactResourceFeeCode enactResourceFeePlan
      .enactResourceFee .enactResourceFee enactResourceFee_every_paragraph (.readCA_47060 (true))
  | .readCA_50101 => interpretationOf library enactResourceFeeCode enactResourceFeePlan
      .enactResourceFee .enactResourceFee enactResourceFee_every_paragraph (.readCA_50101 (true))
  | .readCA_50102 => interpretationOf library enactResourceFeeCode enactResourceFeePlan
      .enactResourceFee .enactResourceFee enactResourceFee_every_paragraph (.readCA_50102 (true))
  | .readCA_50103 => interpretationOf library enactResourceFeeCode enactResourceFeePlan
      .enactResourceFee .enactResourceFee enactResourceFee_every_paragraph (.readCA_50103 (true))
  | .readCA_50106 => interpretationOf library enactResourceFeeCode enactResourceFeePlan
      .enactResourceFee .enactResourceFee enactResourceFee_every_paragraph (.readCA_50106 (true))
  | .readCA_50107 => interpretationOf library enactResourceFeeCode enactResourceFeePlan
      .enactResourceFee .enactResourceFee enactResourceFee_every_paragraph (.readCA_50107 (true))
  | .readCA_50152 => interpretationOf library enactResourceFeeCode enactResourceFeePlan
      .enactResourceFee .enactResourceFee enactResourceFee_every_paragraph (.readCA_50152 (true))
  | .readCA_50157 => interpretationOf library enactResourceFeeCode enactResourceFeePlan
      .enactResourceFee .enactResourceFee enactResourceFee_every_paragraph (.readCA_50157 (true))
  | .readCA_432 => interpretationOf library enactRestrictedLandCode enactRestrictedLandPlan
      .enactRestrictedLand .enactRestrictedLand enactRestrictedLand_every_paragraph (.readCA_432 (true))
  | .readCA_34017 => interpretationOf library enactRetailExciseCode enactRetailExcisePlan
      .enactRetailExcise .enactRetailExcise enactRetailExcise_every_paragraph (.readCA_34017 (true))
  | .readCA_34019_5 => interpretationOf library enactRetailExciseCode enactRetailExcisePlan
      .enactRetailExcise .enactRetailExcise enactRetailExcise_every_paragraph ((let (x1,x2) : Bool × Bool := (true, true); .readCA_34019_5 x1 x2))
  | .readCA_34020 => interpretationOf library enactRetailExciseCode enactRetailExcisePlan
      .enactRetailExcise .enactRetailExcise enactRetailExcise_every_paragraph (.readCA_34020 (true))
  | .readUS_6021 => interpretationOf library enactReturnsDataCode enactReturnsDataPlan
      .enactReturnsData .enactReturnsData enactReturnsData_every_paragraph ((let (x1,x2,x3) : Bool × Bool × Bool := (true, (false, false)); .readUS_6021 x1 x2 x3))
  | .readUS_6036 => interpretationOf library enactReturnsDataCode enactReturnsDataPlan
      .enactReturnsData .enactReturnsData enactReturnsData_every_paragraph ((let (x1,x2) : Bool × Bool := (true, false); .readUS_6036 x1 x2))
  | .readCA_4801 => interpretationOf library enactRollRepairCode enactRollRepairPlan
      .enactRollRepair .enactRollRepair enactRollRepair_every_paragraph (.readCA_4801 (true))
  | .readCA_4802 => interpretationOf library enactRollRepairCode enactRollRepairPlan
      .enactRollRepair .enactRollRepair enactRollRepair_every_paragraph (.readCA_4802 (true))
  | .readCA_4834 => interpretationOf library enactRollRepairCode enactRollRepairPlan
      .enactRollRepair .enactRollRepair enactRollRepair_every_paragraph (.readCA_4834 (true))
  | .readCA_4912 => interpretationOf library enactRollRepairCode enactRollRepairPlan
      .enactRollRepair .enactRollRepair enactRollRepair_every_paragraph (.readCA_4912 ((true, (true, true))))
  | .readCA_4915 => interpretationOf library enactRollRepairCode enactRollRepairPlan
      .enactRollRepair .enactRollRepair enactRollRepair_every_paragraph (.readCA_4915 ((125, 125)))
  | .readCA_4916 => interpretationOf library enactRollRepairCode enactRollRepairPlan
      .enactRollRepair .enactRollRepair enactRollRepair_every_paragraph (.readCA_4916 ((125, 125)))
  | .readCA_4921 => interpretationOf library enactRollRepairCode enactRollRepairPlan
      .enactRollRepair .enactRollRepair enactRollRepair_every_paragraph (.readCA_4921 ((true, (true, true))))
  | .readCA_4924 => interpretationOf library enactRollRepairCode enactRollRepairPlan
      .enactRollRepair .enactRollRepair enactRollRepair_every_paragraph (.readCA_4924 ((125, 125)))
  | .readCA_4925 => interpretationOf library enactRollRepairCode enactRollRepairPlan
      .enactRollRepair .enactRollRepair enactRollRepair_every_paragraph (.readCA_4925 ((125, 125)))
  | .readCA_5088 => interpretationOf library enactRollRepairCode enactRollRepairPlan
      .enactRollRepair .enactRollRepair enactRollRepair_every_paragraph (.readCA_5088 (true))
  | .readCA_17139_5 => interpretationOf library enactSALTCode enactSALTPlan
      .enactSALT .enactSALT enactSALT_every_paragraph (.readCA_17139_5 ((false, 125)))
  | .readCA_4501 => interpretationOf library enactSaleProceedsCode enactSaleProceedsPlan
      .enactSaleProceeds .enactSaleProceeds enactSaleProceeds_every_paragraph (.readCA_4501 (true))
  | .readCA_4526 => interpretationOf library enactSaleProceedsCode enactSaleProceedsPlan
      .enactSaleProceeds .enactSaleProceeds enactSaleProceeds_every_paragraph (.readCA_4526 (true))
  | .readCA_4653_4 => interpretationOf library enactSaleProceedsCode enactSaleProceedsPlan
      .enactSaleProceeds .enactSaleProceeds enactSaleProceeds_every_paragraph ((let (x1,x2,x3,x4) : Nat × Nat × Nat × List Nat := (125, (125, (125, (.cons 125 [])))); .readCA_4653_4 x1 x2 x3 x4))
  | .readCA_4653_6 => interpretationOf library enactSaleProceedsCode enactSaleProceedsPlan
      .enactSaleProceeds .enactSaleProceeds enactSaleProceeds_every_paragraph (.readCA_4653_6 (125))
  | .readCA_4655_2 => interpretationOf library enactSaleProceedsCode enactSaleProceedsPlan
      .enactSaleProceeds .enactSaleProceeds enactSaleProceeds_every_paragraph ((let (x1,x2,x3,x4) : Nat × Nat × Nat × List Nat := (125, (125, (125, (.cons 125 [])))); .readCA_4655_2 x1 x2 x3 x4))
  | .readCA_4656_2 => interpretationOf library enactSaleProceedsCode enactSaleProceedsPlan
      .enactSaleProceeds .enactSaleProceeds enactSaleProceeds_every_paragraph ((let (x1,x2,x3,x4) : Nat × Nat × Nat × List Nat := (2025, 2024, 5000, [3, 2]); .readCA_4656_2 x1 x2 x3 x4))
  | .readCA_4656_3 => interpretationOf library enactSaleProceedsCode enactSaleProceedsPlan
      .enactSaleProceeds .enactSaleProceeds enactSaleProceeds_every_paragraph ((let (x1,x2) : Nat × List Nat := (125, (.cons 125 [])); .readCA_4656_3 x1 x2))
  | .readCA_4658_2 => interpretationOf library enactSaleProceedsCode enactSaleProceedsPlan
      .enactSaleProceeds .enactSaleProceeds enactSaleProceeds_every_paragraph ((let (x1,x2,x3,x4) : Nat × Nat × Nat × List Nat := (2025, 2024, 5000, [3, 2]); .readCA_4658_2 x1 x2 x3 x4))
  | .readCA_4673 => interpretationOf library enactSaleProceedsCode enactSaleProceedsPlan
      .enactSaleProceeds .enactSaleProceeds enactSaleProceeds_every_paragraph (.readCA_4673 (125))
  | .readCA_4707 => interpretationOf library enactSaleProceedsCode enactSaleProceedsPlan
      .enactSaleProceeds .enactSaleProceeds enactSaleProceeds_every_paragraph ((let (x1,x2) : Nat × List Nat := (125, (.cons 125 [])); .readCA_4707 x1 x2))
  | .readCA_4713 => interpretationOf library enactSaleProceedsCode enactSaleProceedsPlan
      .enactSaleProceeds .enactSaleProceeds enactSaleProceeds_every_paragraph ((let (x1,x2,x3) : Bool × Bool × Nat := (true, true, 100000); .readCA_4713 x1 x2 x3))
  | .readCA_6051_3 => interpretationOf library enactSalesActCode enactSalesActPlan
      .enactSalesAct .enactSalesAct enactSalesAct_every_paragraph (.readCA_6051_3 ((⟨2025, 5, 15⟩, true)))
  | .readCA_6092_1 => interpretationOf library enactSalesActCode enactSalesActPlan
      .enactSalesAct .enactSalesAct enactSalesAct_every_paragraph (.readCA_6092_1 ((true, (false, false))))
  | .readCA_6095 => interpretationOf library enactSalesActCode enactSalesActPlan
      .enactSalesAct .enactSalesAct enactSalesAct_every_paragraph (.readCA_6095 ((true, (⟨125, 125⟩, (true, 125)))))
  | .readCA_6201_3 => interpretationOf library enactSalesActCode enactSalesActPlan
      .enactSalesAct .enactSalesAct enactSalesAct_every_paragraph (.readCA_6201_3 ((⟨2025, 5, 15⟩, true)))
  | .readCA_6202_5 => interpretationOf library enactSalesActCode enactSalesActPlan
      .enactSalesAct .enactSalesAct enactSalesAct_every_paragraph (.readCA_6202_5 ((false, (true, true))))
  | .readCA_6245 => interpretationOf library enactSalesActCode enactSalesActPlan
      .enactSalesAct .enactSalesAct enactSalesAct_every_paragraph (.readCA_6245 ((true, (⟨125, 125⟩, (true, 125)))))

def catalog : List Code := [
  .readCA_19542, .readCA_19708, .readCA_19709, .readCA_19710, .readCA_19711,
  .readCA_19714, .readUS_7202, .readUS_7207, .readUS_7209, .readUS_7210,
  .readUS_7231, .readUS_7232, .readUS_7270, .readUS_7273, .readUS_7302,
  .readUS_7401, .readUS_7424, .readUS_7441, .readUS_7446, .readUS_7452,
  .readUS_7455, .readUS_7464, .readUS_7473, .readCA_6351, .readCA_6363_9,
  .readCA_11201, .readCA_11251, .readCA_11293, .readCA_11401, .readCA_11404,
  .readCA_11405, .readCA_11406, .readCA_11701, .readCA_18007, .readCA_18008,
  .readCA_18009, .readCA_17131_10, .readCA_17131_11, .readCA_17158_4, .readCA_17135,
  .readCA_6291, .readCA_205_1, .readCA_17015, .readCA_46001, .readCA_46002,
  .readCA_46003, .readCA_46006, .readCA_46009, .readCA_46051, .readCA_46052,
  .readCA_47015, .readCA_47060, .readCA_50101, .readCA_50102, .readCA_50103,
  .readCA_50106, .readCA_50107, .readCA_50152, .readCA_50157, .readCA_432,
  .readCA_34017, .readCA_34019_5, .readCA_34020, .readUS_6021, .readUS_6036,
  .readCA_4801, .readCA_4802, .readCA_4834, .readCA_4912, .readCA_4915,
  .readCA_4916, .readCA_4921, .readCA_4924, .readCA_4925, .readCA_5088,
  .readCA_17139_5, .readCA_4501, .readCA_4526, .readCA_4653_4, .readCA_4653_6,
  .readCA_4655_2, .readCA_4656_2, .readCA_4656_3, .readCA_4658_2, .readCA_4673,
  .readCA_4707, .readCA_4713, .readCA_6051_3, .readCA_6092_1, .readCA_6095,
  .readCA_6201_3, .readCA_6202_5, .readCA_6245]
end TaxLaw.SectionDecisionsEnactProceedingsLaw
