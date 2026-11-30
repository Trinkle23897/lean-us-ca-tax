import TaxLaw.SectionDecisionsEnactDrinkTaxesRules
namespace TaxLaw.SectionDecisionsEnactDrinkTaxesLaw
open Lean
open TaxLaw.SectionDecisionsLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def enactDrinkTaxesCode : EnactDrinkTaxesInput → Code
  | .readCA_32001 .. => .readCA_32001
  | .readCA_32003 .. => .readCA_32003
  | .readCA_32005 .. => .readCA_32005
  | .readCA_32007 .. => .readCA_32007
  | .readCA_32052 .. => .readCA_32052
  | .readCA_32053 .. => .readCA_32053
  | .readCA_32054 .. => .readCA_32054
  | .readCA_32172 .. => .readCA_32172
  | .readCA_32173 .. => .readCA_32173
  | .readCA_32174 .. => .readCA_32174
  | .readCA_32175 .. => .readCA_32175
  | .readCA_32178 .. => .readCA_32178
  | .readCA_32179 .. => .readCA_32179
  | .readCA_32202 .. => .readCA_32202
  | .readCA_32213 .. => .readCA_32213
  | .readCA_32214 .. => .readCA_32214
  | .readCA_32221 .. => .readCA_32221
  | .readCA_32222 .. => .readCA_32222
  | .readCA_32223 .. => .readCA_32223
  | .readUS_5055 .. => .readUS_5055
  | .readUS_5065 .. => .readUS_5065
  | .readUS_5102 .. => .readUS_5102
  | .readUS_5112 .. => .readUS_5112
  | .readUS_5113 .. => .readUS_5113
  | .readUS_5068 .. => .readUS_5068

theorem enactDrinkTaxes_every_paragraph (x : EnactDrinkTaxesInput) :
    coveredRows (enactDrinkTaxesPlan x) (enactDrinkTaxesCode x).words ∧
    consequence ⟨enactDrinkTaxesCode x,some true,.enactDrinkTaxes x⟩ = .effect (.enactDrinkTaxes (decidePlan (enactDrinkTaxesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactDueProcessCode : EnactDueProcessInput → Code
  | .readCA_19235 .. => .readCA_19235
  | .readUS_6313 .. => .readUS_6313
  | .readUS_6315 .. => .readUS_6315
  | .readUS_6317 .. => .readUS_6317
  | .readUS_6321 .. => .readUS_6321
  | .readUS_6322 .. => .readUS_6322
  | .readUS_6333 .. => .readUS_6333
  | .readUS_6341 .. => .readUS_6341

theorem enactDueProcess_every_paragraph (x : EnactDueProcessInput) :
    coveredRows (enactDueProcessPlan x) (enactDueProcessCode x).words ∧
    consequence ⟨enactDueProcessCode x,some true,.enactDueProcess x⟩ = .effect (.enactDueProcess (decidePlan (enactDueProcessPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactElectionsCode : EnactElectionsInput → Code
  | .readUS_1502 .. => .readUS_1502

theorem enactElections_every_paragraph (x : EnactElectionsInput) :
    coveredRows (enactElectionsPlan x) (enactElectionsCode x).words ∧
    consequence ⟨enactElectionsCode x,some true,.enactElections x⟩ = .effect (.enactElections (decidePlan (enactElectionsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactEnvironmentalCode : EnactEnvironmentalInput → Code
  | .readCA_43001 .. => .readCA_43001
  | .readCA_43003 .. => .readCA_43003
  | .readCA_43005 .. => .readCA_43005
  | .readCA_43006 .. => .readCA_43006
  | .readCA_43007 .. => .readCA_43007
  | .readCA_43008_1 .. => .readCA_43008_1
  | .readCA_43008 .. => .readCA_43008
  | .readCA_43012 .. => .readCA_43012
  | .readCA_43013 .. => .readCA_43013
  | .readCA_43053 .. => .readCA_43053
  | .readCA_43502 .. => .readCA_43502
  | .readCA_43505 .. => .readCA_43505
  | .readCA_43551 .. => .readCA_43551
  | .readCA_43552 .. => .readCA_43552
  | .readCA_43553 .. => .readCA_43553
  | .readCA_43554 .. => .readCA_43554
  | .readCA_43555 .. => .readCA_43555
  | .readCA_43603 .. => .readCA_43603
  | .readCA_43800 .. => .readCA_43800
  | .readCA_43802 .. => .readCA_43802
  | .readCA_43803 .. => .readCA_43803
  | .readCA_43805 .. => .readCA_43805
  | .readCA_43808 .. => .readCA_43808
  | .readCA_43810 .. => .readCA_43810
  | .readCA_44000 .. => .readCA_44000
  | .readCA_44001 .. => .readCA_44001
  | .readCA_44003 .. => .readCA_44003
  | .readCA_44007 .. => .readCA_44007

theorem enactEnvironmental_every_paragraph (x : EnactEnvironmentalInput) :
    coveredRows (enactEnvironmentalPlan x) (enactEnvironmentalCode x).words ∧
    consequence ⟨enactEnvironmentalCode x,some true,.enactEnvironmental x⟩ = .effect (.enactEnvironmental (decidePlan (enactEnvironmentalPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactEnvironmentalFromCA_45001Code : EnactEnvironmentalFromCA_45001Input → Code
  | .readCA_45001 .. => .readCA_45001
  | .readCA_45003 .. => .readCA_45003
  | .readCA_45005 .. => .readCA_45005
  | .readCA_45006 .. => .readCA_45006
  | .readCA_45007 .. => .readCA_45007
  | .readCA_45009 .. => .readCA_45009
  | .readCA_45852 .. => .readCA_45852
  | .readCA_45855 .. => .readCA_45855
  | .readCA_45952 .. => .readCA_45952
  | .readCA_45983 .. => .readCA_45983
  | .readCA_45984 .. => .readCA_45984
  | .readCA_53000 .. => .readCA_53000
  | .readCA_53003 .. => .readCA_53003
  | .readCA_53007 .. => .readCA_53007
  | .readCA_55001 .. => .readCA_55001
  | .readCA_55003 .. => .readCA_55003
  | .readCA_55004 .. => .readCA_55004
  | .readCA_55021 .. => .readCA_55021
  | .readCA_55302 .. => .readCA_55302
  | .readCA_55362 .. => .readCA_55362

theorem enactEnvironmentalFromCA_45001_every_paragraph (x : EnactEnvironmentalFromCA_45001Input) :
    coveredRows (enactEnvironmentalFromCA_45001Plan x) (enactEnvironmentalFromCA_45001Code x).words ∧
    consequence ⟨enactEnvironmentalFromCA_45001Code x,some true,.enactEnvironmentalFromCA_45001 x⟩ = .effect (.enactEnvironmentalFromCA_45001 (decidePlan (enactEnvironmentalFromCA_45001Plan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactEscapeRollCode : EnactEscapeRollInput → Code
  | .readCA_1251 .. => .readCA_1251
  | .readCA_1256 .. => .readCA_1256
  | .readCA_1363 .. => .readCA_1363
  | .readCA_1364 .. => .readCA_1364
  | .readCA_321 .. => .readCA_321
  | .readCA_410 .. => .readCA_410
  | .readCA_413 .. => .readCA_413
  | .readCA_448 .. => .readCA_448
  | .readCA_456 .. => .readCA_456
  | .readCA_459_5 .. => .readCA_459_5
  | .readCA_464 .. => .readCA_464
  | .readCA_501 .. => .readCA_501
  | .readCA_503 .. => .readCA_503
  | .readCA_505 .. => .readCA_505
  | .readCA_531_3 .. => .readCA_531_3
  | .readCA_531_4 .. => .readCA_531_4
  | .readCA_531_5 .. => .readCA_531_5
  | .readCA_535 .. => .readCA_535
  | .readCA_504 .. => .readCA_504
  | .readCA_506 .. => .readCA_506
  | .readCA_531_1 .. => .readCA_531_1

theorem enactEscapeRoll_every_paragraph (x : EnactEscapeRollInput) :
    coveredRows (enactEscapeRollPlan x) (enactEscapeRollCode x).words ∧
    consequence ⟨enactEscapeRollCode x,some true,.enactEscapeRoll x⟩ = .effect (.enactEscapeRoll (decidePlan (enactEscapeRollPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactExaminationCode : EnactExaminationInput → Code
  | .readUS_7510 .. => .readUS_7510

theorem enactExamination_every_paragraph (x : EnactExaminationInput) :
    coveredRows (enactExaminationPlan x) (enactExaminationCode x).words ∧
    consequence ⟨enactExaminationCode x,some true,.enactExamination x⟩ = .effect (.enactExamination (decidePlan (enactExaminationPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactExciseAssessmentCode : EnactExciseAssessmentInput → Code
  | .readCA_30213 .. => .readCA_30213
  | .readCA_30215 .. => .readCA_30215
  | .readCA_60201_2 .. => .readCA_60201_2
  | .readCA_60364 .. => .readCA_60364
  | .readCA_60366 .. => .readCA_60366
  | .readCA_7730 .. => .readCA_7730
  | .readCA_7732 .. => .readCA_7732

theorem enactExciseAssessment_every_paragraph (x : EnactExciseAssessmentInput) :
    coveredRows (enactExciseAssessmentPlan x) (enactExciseAssessmentCode x).words ∧
    consequence ⟨enactExciseAssessmentCode x,some true,.enactExciseAssessment x⟩ = .effect (.enactExciseAssessment (decidePlan (enactExciseAssessmentPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .readCA_32001 => interpretationOf library enactDrinkTaxesCode enactDrinkTaxesPlan
      .enactDrinkTaxes .enactDrinkTaxes enactDrinkTaxes_every_paragraph (.readCA_32001 (.unit))
  | .readCA_32003 => interpretationOf library enactDrinkTaxesCode enactDrinkTaxesPlan
      .enactDrinkTaxes .enactDrinkTaxes enactDrinkTaxes_every_paragraph (.readCA_32003 ((true, (true, (true, true)))))
  | .readCA_32005 => interpretationOf library enactDrinkTaxesCode enactDrinkTaxesPlan
      .enactDrinkTaxes .enactDrinkTaxes enactDrinkTaxes_every_paragraph (.readCA_32005 (true))
  | .readCA_32007 => interpretationOf library enactDrinkTaxesCode enactDrinkTaxesPlan
      .enactDrinkTaxes .enactDrinkTaxes enactDrinkTaxes_every_paragraph (.readCA_32007 ((true, true)))
  | .readCA_32052 => interpretationOf library enactDrinkTaxesCode enactDrinkTaxesPlan
      .enactDrinkTaxes .enactDrinkTaxes enactDrinkTaxes_every_paragraph (.readCA_32052 ((true, (true, (125, true)))))
  | .readCA_32053 => interpretationOf library enactDrinkTaxesCode enactDrinkTaxesPlan
      .enactDrinkTaxes .enactDrinkTaxes enactDrinkTaxes_every_paragraph (.readCA_32053 ((true, (true, (125, true)))))
  | .readCA_32054 => interpretationOf library enactDrinkTaxesCode enactDrinkTaxesPlan
      .enactDrinkTaxes .enactDrinkTaxes enactDrinkTaxes_every_paragraph ((let (x1,x2) : Bool × Bool := (true, true); .readCA_32054 x1 x2))
  | .readCA_32172 => interpretationOf library enactDrinkTaxesCode enactDrinkTaxesPlan
      .enactDrinkTaxes .enactDrinkTaxes enactDrinkTaxes_every_paragraph (.readCA_32172 (true))
  | .readCA_32173 => interpretationOf library enactDrinkTaxesCode enactDrinkTaxesPlan
      .enactDrinkTaxes .enactDrinkTaxes enactDrinkTaxes_every_paragraph (.readCA_32173 (⟨true, true, true, true, none, true, true, true, true, false⟩))
  | .readCA_32174 => interpretationOf library enactDrinkTaxesCode enactDrinkTaxesPlan
      .enactDrinkTaxes .enactDrinkTaxes enactDrinkTaxes_every_paragraph (.readCA_32174 (true))
  | .readCA_32175 => interpretationOf library enactDrinkTaxesCode enactDrinkTaxesPlan
      .enactDrinkTaxes .enactDrinkTaxes enactDrinkTaxes_every_paragraph (.readCA_32175 (⟨true, true, true, true, none, true, true, true, true, false⟩))
  | .readCA_32178 => interpretationOf library enactDrinkTaxesCode enactDrinkTaxesPlan
      .enactDrinkTaxes .enactDrinkTaxes enactDrinkTaxes_every_paragraph (.readCA_32178 ((true, 125)))
  | .readCA_32179 => interpretationOf library enactDrinkTaxesCode enactDrinkTaxesPlan
      .enactDrinkTaxes .enactDrinkTaxes enactDrinkTaxes_every_paragraph (.readCA_32179 (true))
  | .readCA_32202 => interpretationOf library enactDrinkTaxesCode enactDrinkTaxesPlan
      .enactDrinkTaxes .enactDrinkTaxes enactDrinkTaxes_every_paragraph ((let (x1,x2) : TaxLaw.Date × TaxLaw.DrinkTaxes.Sale := (⟨2025, 5, 15⟩, ⟨true, true, false, .distilled, 125, 125⟩); .readCA_32202 x1 x2))
  | .readCA_32213 => interpretationOf library enactDrinkTaxesCode enactDrinkTaxesPlan
      .enactDrinkTaxes .enactDrinkTaxes enactDrinkTaxes_every_paragraph (.readCA_32213 (true))
  | .readCA_32214 => interpretationOf library enactDrinkTaxesCode enactDrinkTaxesPlan
      .enactDrinkTaxes .enactDrinkTaxes enactDrinkTaxes_every_paragraph (.readCA_32214 ((true, 125)))
  | .readCA_32221 => interpretationOf library enactDrinkTaxesCode enactDrinkTaxesPlan
      .enactDrinkTaxes .enactDrinkTaxes enactDrinkTaxes_every_paragraph ((let (x1,x2,x3) : Bool × Bool × TaxLaw.DrinkTaxes.Sale := (true, (false, ⟨true, true, true, .beer, 125, 125⟩)); .readCA_32221 x1 x2 x3))
  | .readCA_32222 => interpretationOf library enactDrinkTaxesCode enactDrinkTaxesPlan
      .enactDrinkTaxes .enactDrinkTaxes enactDrinkTaxes_every_paragraph (.readCA_32222 (⟨true, true, false, .distilled, 125, 125⟩))
  | .readCA_32223 => interpretationOf library enactDrinkTaxesCode enactDrinkTaxesPlan
      .enactDrinkTaxes .enactDrinkTaxes enactDrinkTaxes_every_paragraph ((let (x1,x2) : Nat × Bool := (125, true); .readCA_32223 x1 x2))
  | .readUS_5055 => interpretationOf library enactDrinkTaxesCode enactDrinkTaxesPlan
      .enactDrinkTaxes .enactDrinkTaxes enactDrinkTaxes_every_paragraph (.readUS_5055 ((true, 125)))
  | .readUS_5065 => interpretationOf library enactDrinkTaxesCode enactDrinkTaxesPlan
      .enactDrinkTaxes .enactDrinkTaxes enactDrinkTaxes_every_paragraph (.readUS_5065 (true))
  | .readUS_5102 => interpretationOf library enactDrinkTaxesCode enactDrinkTaxesPlan
      .enactDrinkTaxes .enactDrinkTaxes enactDrinkTaxes_every_paragraph ((let (x1,x2) : Bool × Bool := (true, true); .readUS_5102 x1 x2))
  | .readUS_5112 => interpretationOf library enactDrinkTaxesCode enactDrinkTaxesPlan
      .enactDrinkTaxes .enactDrinkTaxes enactDrinkTaxes_every_paragraph (.readUS_5112 (true))
  | .readUS_5113 => interpretationOf library enactDrinkTaxesCode enactDrinkTaxesPlan
      .enactDrinkTaxes .enactDrinkTaxes enactDrinkTaxes_every_paragraph (.readUS_5113 (true))
  | .readUS_5068 => interpretationOf library enactDrinkTaxesCode enactDrinkTaxesPlan
      .enactDrinkTaxes .enactDrinkTaxes enactDrinkTaxes_every_paragraph (.readUS_5068 (.unit))
  | .readCA_19235 => interpretationOf library enactDueProcessCode enactDueProcessPlan
      .enactDueProcess .enactDueProcess enactDueProcess_every_paragraph (.readCA_19235 (⟨125, 125, true, true, 125⟩))
  | .readUS_6313 => interpretationOf library enactDueProcessCode enactDueProcessPlan
      .enactDueProcess .enactDueProcess enactDueProcess_every_paragraph (.readUS_6313 ((125, 125)))
  | .readUS_6315 => interpretationOf library enactDueProcessCode enactDueProcessPlan
      .enactDueProcess .enactDueProcess enactDueProcess_every_paragraph (.readUS_6315 ((125, (125, 125))))
  | .readUS_6317 => interpretationOf library enactDueProcessCode enactDueProcessPlan
      .enactDueProcess .enactDueProcess enactDueProcess_every_paragraph (.readUS_6317 ((125, (125, 125))))
  | .readUS_6321 => interpretationOf library enactDueProcessCode enactDueProcessPlan
      .enactDueProcess .enactDueProcess enactDueProcess_every_paragraph (.readUS_6321 (⟨⟨2025, 5, 15⟩, none, true, 125, 125, false⟩))
  | .readUS_6322 => interpretationOf library enactDueProcessCode enactDueProcessPlan
      .enactDueProcess .enactDueProcess enactDueProcess_every_paragraph (.readUS_6322 (⟨⟨2025, 5, 15⟩, none, true, 125, 125, false⟩))
  | .readUS_6333 => interpretationOf library enactDueProcessCode enactDueProcessPlan
      .enactDueProcess .enactDueProcess enactDueProcess_every_paragraph ((let (x1,x2,x3) : Bool × Bool × Bool := (true, (true, true)); .readUS_6333 x1 x2 x3))
  | .readUS_6341 => interpretationOf library enactDueProcessCode enactDueProcessPlan
      .enactDueProcess .enactDueProcess enactDueProcess_every_paragraph (.readUS_6341 (125))
  | .readUS_1502 => interpretationOf library enactElectionsCode enactElectionsPlan
      .enactElections .enactElections enactElections_every_paragraph (.readUS_1502 ((true, true)))
  | .readCA_43001 => interpretationOf library enactEnvironmentalCode enactEnvironmentalPlan
      .enactEnvironmental .enactEnvironmental enactEnvironmental_every_paragraph (.readCA_43001 (true))
  | .readCA_43003 => interpretationOf library enactEnvironmentalCode enactEnvironmentalPlan
      .enactEnvironmental .enactEnvironmental enactEnvironmental_every_paragraph (.readCA_43003 (true))
  | .readCA_43005 => interpretationOf library enactEnvironmentalCode enactEnvironmentalPlan
      .enactEnvironmental .enactEnvironmental enactEnvironmental_every_paragraph (.readCA_43005 ((true, true)))
  | .readCA_43006 => interpretationOf library enactEnvironmentalCode enactEnvironmentalPlan
      .enactEnvironmental .enactEnvironmental enactEnvironmental_every_paragraph (.readCA_43006 ((true, true)))
  | .readCA_43007 => interpretationOf library enactEnvironmentalCode enactEnvironmentalPlan
      .enactEnvironmental .enactEnvironmental enactEnvironmental_every_paragraph (.readCA_43007 (true))
  | .readCA_43008_1 => interpretationOf library enactEnvironmentalCode enactEnvironmentalPlan
      .enactEnvironmental .enactEnvironmental enactEnvironmental_every_paragraph (.readCA_43008_1 (true))
  | .readCA_43008 => interpretationOf library enactEnvironmentalCode enactEnvironmentalPlan
      .enactEnvironmental .enactEnvironmental enactEnvironmental_every_paragraph (.readCA_43008 (true))
  | .readCA_43012 => interpretationOf library enactEnvironmentalCode enactEnvironmentalPlan
      .enactEnvironmental .enactEnvironmental enactEnvironmental_every_paragraph (.readCA_43012 (true))
  | .readCA_43013 => interpretationOf library enactEnvironmentalCode enactEnvironmentalPlan
      .enactEnvironmental .enactEnvironmental enactEnvironmental_every_paragraph (.readCA_43013 (true))
  | .readCA_43053 => interpretationOf library enactEnvironmentalCode enactEnvironmentalPlan
      .enactEnvironmental .enactEnvironmental enactEnvironmental_every_paragraph (.readCA_43053 ({ calendar := 2025, fullyChargeableBySiteMilliTons := [4999, 4000], dtscIndustryAndEmployerNotExempt := true, groupCountAndMinutesEmployedHere := [(99, 36000), (1, 30000)], ordinarySubjectsCompleteSitesAndWorkersConfirmed := true }))
  | .readCA_43502 => interpretationOf library enactEnvironmentalCode enactEnvironmentalPlan
      .enactEnvironmental .enactEnvironmental enactEnvironmental_every_paragraph (.readCA_43502 ((true, true)))
  | .readCA_43505 => interpretationOf library enactEnvironmentalCode enactEnvironmentalPlan
      .enactEnvironmental .enactEnvironmental enactEnvironmental_every_paragraph (.readCA_43505 (true))
  | .readCA_43551 => interpretationOf library enactEnvironmentalCode enactEnvironmentalPlan
      .enactEnvironmental .enactEnvironmental enactEnvironmental_every_paragraph (.readCA_43551 ((43055, (false, 43055))))
  | .readCA_43552 => interpretationOf library enactEnvironmentalCode enactEnvironmentalPlan
      .enactEnvironmental .enactEnvironmental enactEnvironmental_every_paragraph (.readCA_43552 ((43054, (false, 1))))
  | .readCA_43553 => interpretationOf library enactEnvironmentalCode enactEnvironmentalPlan
      .enactEnvironmental .enactEnvironmental enactEnvironmental_every_paragraph (.readCA_43553 ((43056, (false, 43056))))
  | .readCA_43554 => interpretationOf library enactEnvironmentalCode enactEnvironmentalPlan
      .enactEnvironmental .enactEnvironmental enactEnvironmental_every_paragraph (.readCA_43554 ((43057, (true, 43057))))
  | .readCA_43555 => interpretationOf library enactEnvironmentalCode enactEnvironmentalPlan
      .enactEnvironmental .enactEnvironmental enactEnvironmental_every_paragraph (.readCA_43555 ((43051, (true, 43051))))
  | .readCA_43603 => interpretationOf library enactEnvironmentalCode enactEnvironmentalPlan
      .enactEnvironmental .enactEnvironmental enactEnvironmental_every_paragraph (.readCA_43603 ((true, (true, (true, true)))))
  | .readCA_43800 => interpretationOf library enactEnvironmentalCode enactEnvironmentalPlan
      .enactEnvironmental .enactEnvironmental enactEnvironmental_every_paragraph (.readCA_43800 (true))
  | .readCA_43802 => interpretationOf library enactEnvironmentalCode enactEnvironmentalPlan
      .enactEnvironmental .enactEnvironmental enactEnvironmental_every_paragraph (.readCA_43802 (true))
  | .readCA_43803 => interpretationOf library enactEnvironmentalCode enactEnvironmentalPlan
      .enactEnvironmental .enactEnvironmental enactEnvironmental_every_paragraph (.readCA_43803 (true))
  | .readCA_43805 => interpretationOf library enactEnvironmentalCode enactEnvironmentalPlan
      .enactEnvironmental .enactEnvironmental enactEnvironmental_every_paragraph (.readCA_43805 (true))
  | .readCA_43808 => interpretationOf library enactEnvironmentalCode enactEnvironmentalPlan
      .enactEnvironmental .enactEnvironmental enactEnvironmental_every_paragraph (.readCA_43808 (true))
  | .readCA_43810 => interpretationOf library enactEnvironmentalCode enactEnvironmentalPlan
      .enactEnvironmental .enactEnvironmental enactEnvironmental_every_paragraph (.readCA_43810 (true))
  | .readCA_44000 => interpretationOf library enactEnvironmentalCode enactEnvironmentalPlan
      .enactEnvironmental .enactEnvironmental enactEnvironmental_every_paragraph (.readCA_44000 (true))
  | .readCA_44001 => interpretationOf library enactEnvironmentalCode enactEnvironmentalPlan
      .enactEnvironmental .enactEnvironmental enactEnvironmental_every_paragraph (.readCA_44001 (true))
  | .readCA_44003 => interpretationOf library enactEnvironmentalCode enactEnvironmentalPlan
      .enactEnvironmental .enactEnvironmental enactEnvironmental_every_paragraph (.readCA_44003 ({ day := { year := 2025, month := 4, day := 5 }, arrivalHere := true, tonnage := 300, otherwiseSubject71200 := true, exempt71202 := false, fromOutside := false, solelyInterCaliforniaWithoutOutsidePortOrEEZ := true, assessedOn := { year := 2025, month := 5, day := 3 }, authorizedReturnPeriodEnd := none, usQualifyingCommercialCargo := true, usExempt := false, exported := false, usValueDollars := 80000, classificationAndRouteConfirmed := true }))
  | .readCA_44007 => interpretationOf library enactEnvironmentalCode enactEnvironmentalPlan
      .enactEnvironmental .enactEnvironmental enactEnvironmental_every_paragraph (.readCA_44007 (true))
  | .readCA_45001 => interpretationOf library enactEnvironmentalFromCA_45001Code enactEnvironmentalFromCA_45001Plan
      .enactEnvironmentalFromCA_45001 .enactEnvironmentalFromCA_45001 enactEnvironmentalFromCA_45001_every_paragraph (.readCA_45001 (true))
  | .readCA_45003 => interpretationOf library enactEnvironmentalFromCA_45001Code enactEnvironmentalFromCA_45001Plan
      .enactEnvironmentalFromCA_45001 .enactEnvironmentalFromCA_45001 enactEnvironmentalFromCA_45001_every_paragraph (.readCA_45003 (true))
  | .readCA_45005 => interpretationOf library enactEnvironmentalFromCA_45001Code enactEnvironmentalFromCA_45001Plan
      .enactEnvironmentalFromCA_45001 .enactEnvironmentalFromCA_45001 enactEnvironmentalFromCA_45001_every_paragraph (.readCA_45005 ((true, true)))
  | .readCA_45006 => interpretationOf library enactEnvironmentalFromCA_45001Code enactEnvironmentalFromCA_45001Plan
      .enactEnvironmentalFromCA_45001 .enactEnvironmentalFromCA_45001 enactEnvironmentalFromCA_45001_every_paragraph (.readCA_45006 ((true, (true, (true, true)))))
  | .readCA_45007 => interpretationOf library enactEnvironmentalFromCA_45001Code enactEnvironmentalFromCA_45001Plan
      .enactEnvironmentalFromCA_45001 .enactEnvironmentalFromCA_45001 enactEnvironmentalFromCA_45001_every_paragraph (.readCA_45007 (true))
  | .readCA_45009 => interpretationOf library enactEnvironmentalFromCA_45001Code enactEnvironmentalFromCA_45001Plan
      .enactEnvironmentalFromCA_45001 .enactEnvironmentalFromCA_45001 enactEnvironmentalFromCA_45001_every_paragraph (.readCA_45009 (true))
  | .readCA_45852 => interpretationOf library enactEnvironmentalFromCA_45001Code enactEnvironmentalFromCA_45001Plan
      .enactEnvironmentalFromCA_45001 .enactEnvironmentalFromCA_45001 enactEnvironmentalFromCA_45001_every_paragraph (.readCA_45852 ((true, true)))
  | .readCA_45855 => interpretationOf library enactEnvironmentalFromCA_45001Code enactEnvironmentalFromCA_45001Plan
      .enactEnvironmentalFromCA_45001 .enactEnvironmentalFromCA_45001 enactEnvironmentalFromCA_45001_every_paragraph (.readCA_45855 (true))
  | .readCA_45952 => interpretationOf library enactEnvironmentalFromCA_45001Code enactEnvironmentalFromCA_45001Plan
      .enactEnvironmentalFromCA_45001 .enactEnvironmentalFromCA_45001 enactEnvironmentalFromCA_45001_every_paragraph (.readCA_45952 ((true, (true, (true, true)))))
  | .readCA_45983 => interpretationOf library enactEnvironmentalFromCA_45001Code enactEnvironmentalFromCA_45001Plan
      .enactEnvironmentalFromCA_45001 .enactEnvironmentalFromCA_45001 enactEnvironmentalFromCA_45001_every_paragraph (.readCA_45983 ((true, (true, true))))
  | .readCA_45984 => interpretationOf library enactEnvironmentalFromCA_45001Code enactEnvironmentalFromCA_45001Plan
      .enactEnvironmentalFromCA_45001 .enactEnvironmentalFromCA_45001 enactEnvironmentalFromCA_45001_every_paragraph (.readCA_45984 (true))
  | .readCA_53000 => interpretationOf library enactEnvironmentalFromCA_45001Code enactEnvironmentalFromCA_45001Plan
      .enactEnvironmentalFromCA_45001 .enactEnvironmentalFromCA_45001 enactEnvironmentalFromCA_45001_every_paragraph (.readCA_53000 (true))
  | .readCA_53003 => interpretationOf library enactEnvironmentalFromCA_45001Code enactEnvironmentalFromCA_45001Plan
      .enactEnvironmentalFromCA_45001 .enactEnvironmentalFromCA_45001 enactEnvironmentalFromCA_45001_every_paragraph (.readCA_53003 (true))
  | .readCA_53007 => interpretationOf library enactEnvironmentalFromCA_45001Code enactEnvironmentalFromCA_45001Plan
      .enactEnvironmentalFromCA_45001 .enactEnvironmentalFromCA_45001 enactEnvironmentalFromCA_45001_every_paragraph (.readCA_53007 (true))
  | .readCA_55001 => interpretationOf library enactEnvironmentalFromCA_45001Code enactEnvironmentalFromCA_45001Plan
      .enactEnvironmentalFromCA_45001 .enactEnvironmentalFromCA_45001 enactEnvironmentalFromCA_45001_every_paragraph (.readCA_55001 (true))
  | .readCA_55003 => interpretationOf library enactEnvironmentalFromCA_45001Code enactEnvironmentalFromCA_45001Plan
      .enactEnvironmentalFromCA_45001 .enactEnvironmentalFromCA_45001 enactEnvironmentalFromCA_45001_every_paragraph (.readCA_55003 (true))
  | .readCA_55004 => interpretationOf library enactEnvironmentalFromCA_45001Code enactEnvironmentalFromCA_45001Plan
      .enactEnvironmentalFromCA_45001 .enactEnvironmentalFromCA_45001 enactEnvironmentalFromCA_45001_every_paragraph (.readCA_55004 (true))
  | .readCA_55021 => interpretationOf library enactEnvironmentalFromCA_45001Code enactEnvironmentalFromCA_45001Plan
      .enactEnvironmentalFromCA_45001 .enactEnvironmentalFromCA_45001 enactEnvironmentalFromCA_45001_every_paragraph (.readCA_55021 (true))
  | .readCA_55302 => interpretationOf library enactEnvironmentalFromCA_45001Code enactEnvironmentalFromCA_45001Plan
      .enactEnvironmentalFromCA_45001 .enactEnvironmentalFromCA_45001 enactEnvironmentalFromCA_45001_every_paragraph (.readCA_55302 ((true, true)))
  | .readCA_55362 => interpretationOf library enactEnvironmentalFromCA_45001Code enactEnvironmentalFromCA_45001Plan
      .enactEnvironmentalFromCA_45001 .enactEnvironmentalFromCA_45001 enactEnvironmentalFromCA_45001_every_paragraph (.readCA_55362 ((true, (true, (true, true)))))
  | .readCA_1251 => interpretationOf library enactEscapeRollCode enactEscapeRollPlan
      .enactEscapeRoll .enactEscapeRoll enactEscapeRoll_every_paragraph (.readCA_1251 (true))
  | .readCA_1256 => interpretationOf library enactEscapeRollCode enactEscapeRollPlan
      .enactEscapeRoll .enactEscapeRoll enactEscapeRoll_every_paragraph (.readCA_1256 (true))
  | .readCA_1363 => interpretationOf library enactEscapeRollCode enactEscapeRollPlan
      .enactEscapeRoll .enactEscapeRoll enactEscapeRoll_every_paragraph (.readCA_1363 (true))
  | .readCA_1364 => interpretationOf library enactEscapeRollCode enactEscapeRollPlan
      .enactEscapeRoll .enactEscapeRoll enactEscapeRoll_every_paragraph (.readCA_1364 (true))
  | .readCA_321 => interpretationOf library enactEscapeRollCode enactEscapeRollPlan
      .enactEscapeRoll .enactEscapeRoll enactEscapeRoll_every_paragraph (.readCA_321 (true))
  | .readCA_410 => interpretationOf library enactEscapeRollCode enactEscapeRollPlan
      .enactEscapeRoll .enactEscapeRoll enactEscapeRoll_every_paragraph (.readCA_410 (true))
  | .readCA_413 => interpretationOf library enactEscapeRollCode enactEscapeRollPlan
      .enactEscapeRoll .enactEscapeRoll enactEscapeRoll_every_paragraph (.readCA_413 (true))
  | .readCA_448 => interpretationOf library enactEscapeRollCode enactEscapeRollPlan
      .enactEscapeRoll .enactEscapeRoll enactEscapeRoll_every_paragraph (.readCA_448 (true))
  | .readCA_456 => interpretationOf library enactEscapeRollCode enactEscapeRollPlan
      .enactEscapeRoll .enactEscapeRoll enactEscapeRoll_every_paragraph ((let (x1,x2) : Bool × Bool := (true, true); .readCA_456 x1 x2))
  | .readCA_459_5 => interpretationOf library enactEscapeRollCode enactEscapeRollPlan
      .enactEscapeRoll .enactEscapeRoll enactEscapeRoll_every_paragraph (.readCA_459_5 (true))
  | .readCA_464 => interpretationOf library enactEscapeRollCode enactEscapeRollPlan
      .enactEscapeRoll .enactEscapeRoll enactEscapeRoll_every_paragraph (.readCA_464 (true))
  | .readCA_501 => interpretationOf library enactEscapeRollCode enactEscapeRollPlan
      .enactEscapeRoll .enactEscapeRoll enactEscapeRoll_every_paragraph ((let (x1,x2) : Bool × Bool := (true, true); .readCA_501 x1 x2))
  | .readCA_503 => interpretationOf library enactEscapeRollCode enactEscapeRollPlan
      .enactEscapeRoll .enactEscapeRoll enactEscapeRoll_every_paragraph (.readCA_503 ((125, true)))
  | .readCA_505 => interpretationOf library enactEscapeRollCode enactEscapeRollPlan
      .enactEscapeRoll .enactEscapeRoll enactEscapeRoll_every_paragraph (.readCA_505 (true))
  | .readCA_531_3 => interpretationOf library enactEscapeRollCode enactEscapeRollPlan
      .enactEscapeRoll .enactEscapeRoll enactEscapeRoll_every_paragraph (.readCA_531_3 ((true, true)))
  | .readCA_531_4 => interpretationOf library enactEscapeRollCode enactEscapeRollPlan
      .enactEscapeRoll .enactEscapeRoll enactEscapeRoll_every_paragraph (.readCA_531_4 ((true, true)))
  | .readCA_531_5 => interpretationOf library enactEscapeRollCode enactEscapeRollPlan
      .enactEscapeRoll .enactEscapeRoll enactEscapeRoll_every_paragraph ((let (x1,x2) : Bool × Bool := (true, true); .readCA_531_5 x1 x2))
  | .readCA_535 => interpretationOf library enactEscapeRollCode enactEscapeRollPlan
      .enactEscapeRoll .enactEscapeRoll enactEscapeRoll_every_paragraph (.readCA_535 (true))
  | .readCA_504 => interpretationOf library enactEscapeRollCode enactEscapeRollPlan
      .enactEscapeRoll .enactEscapeRoll enactEscapeRoll_every_paragraph (.readCA_504 ((125, true)))
  | .readCA_506 => interpretationOf library enactEscapeRollCode enactEscapeRollPlan
      .enactEscapeRoll .enactEscapeRoll enactEscapeRoll_every_paragraph (.readCA_506 ((.cons ⟨125, 5⟩ [])))
  | .readCA_531_1 => interpretationOf library enactEscapeRollCode enactEscapeRollPlan
      .enactEscapeRoll .enactEscapeRoll enactEscapeRoll_every_paragraph (.readCA_531_1 (TaxLaw.EscapeRoll.homeError false))
  | .readUS_7510 => interpretationOf library enactExaminationCode enactExaminationPlan
      .enactExamination .enactExamination enactExamination_every_paragraph ((let (x1,x2) : Bool × Bool := (true, true); .readUS_7510 x1 x2))
  | .readCA_30213 => interpretationOf library enactExciseAssessmentCode enactExciseAssessmentPlan
      .enactExciseAssessment .enactExciseAssessment enactExciseAssessment_every_paragraph ((let (x1,x2) : Bool × TaxLaw.ExciseSecurity.Amounts := (true, ⟨125, 125, 125⟩); .readCA_30213 x1 x2))
  | .readCA_30215 => interpretationOf library enactExciseAssessmentCode enactExciseAssessmentPlan
      .enactExciseAssessment .enactExciseAssessment enactExciseAssessment_every_paragraph (.readCA_30215 (true))
  | .readCA_60201_2 => interpretationOf library enactExciseAssessmentCode enactExciseAssessmentPlan
      .enactExciseAssessment .enactExciseAssessment enactExciseAssessment_every_paragraph ((let (x1,x2,x3,x4,x5,x6,x7) : Bool × Bool × Bool × Bool × TaxLaw.Date × Option TaxLaw.Date × List TaxLaw.Date := (true, (true, (true, (true, (⟨2025, 5, 15⟩, (none, (.cons ⟨2025, 5, 15⟩ []))))))); .readCA_60201_2 x1 x2 x3 x4 x5 x6 x7))
  | .readCA_60364 => interpretationOf library enactExciseAssessmentCode enactExciseAssessmentPlan
      .enactExciseAssessment .enactExciseAssessment enactExciseAssessment_every_paragraph (.readCA_60364 ((true, ⟨125, 125, 125⟩)))
  | .readCA_60366 => interpretationOf library enactExciseAssessmentCode enactExciseAssessmentPlan
      .enactExciseAssessment .enactExciseAssessment enactExciseAssessment_every_paragraph (.readCA_60366 (true))
  | .readCA_7730 => interpretationOf library enactExciseAssessmentCode enactExciseAssessmentPlan
      .enactExciseAssessment .enactExciseAssessment enactExciseAssessment_every_paragraph (.readCA_7730 ((true, ⟨125, 125, 125⟩)))
  | .readCA_7732 => interpretationOf library enactExciseAssessmentCode enactExciseAssessmentPlan
      .enactExciseAssessment .enactExciseAssessment enactExciseAssessment_every_paragraph (.readCA_7732 (true))

def catalog : List Code := [
  .readCA_32001, .readCA_32003, .readCA_32005, .readCA_32007, .readCA_32052,
  .readCA_32053, .readCA_32054, .readCA_32172, .readCA_32173, .readCA_32174,
  .readCA_32175, .readCA_32178, .readCA_32179, .readCA_32202, .readCA_32213,
  .readCA_32214, .readCA_32221, .readCA_32222, .readCA_32223, .readUS_5055,
  .readUS_5065, .readUS_5102, .readUS_5112, .readUS_5113, .readUS_5068,
  .readCA_19235, .readUS_6313, .readUS_6315, .readUS_6317, .readUS_6321,
  .readUS_6322, .readUS_6333, .readUS_6341, .readUS_1502, .readCA_43001,
  .readCA_43003, .readCA_43005, .readCA_43006, .readCA_43007, .readCA_43008_1,
  .readCA_43008, .readCA_43012, .readCA_43013, .readCA_43053, .readCA_43502,
  .readCA_43505, .readCA_43551, .readCA_43552, .readCA_43553, .readCA_43554,
  .readCA_43555, .readCA_43603, .readCA_43800, .readCA_43802, .readCA_43803,
  .readCA_43805, .readCA_43808, .readCA_43810, .readCA_44000, .readCA_44001,
  .readCA_44003, .readCA_44007, .readCA_45001, .readCA_45003, .readCA_45005,
  .readCA_45006, .readCA_45007, .readCA_45009, .readCA_45852, .readCA_45855,
  .readCA_45952, .readCA_45983, .readCA_45984, .readCA_53000, .readCA_53003,
  .readCA_53007, .readCA_55001, .readCA_55003, .readCA_55004, .readCA_55021,
  .readCA_55302, .readCA_55362, .readCA_1251, .readCA_1256, .readCA_1363,
  .readCA_1364, .readCA_321, .readCA_410, .readCA_413, .readCA_448,
  .readCA_456, .readCA_459_5, .readCA_464, .readCA_501, .readCA_503,
  .readCA_505, .readCA_531_3, .readCA_531_4, .readCA_531_5, .readCA_535,
  .readCA_504, .readCA_506, .readCA_531_1, .readUS_7510, .readCA_30213,
  .readCA_30215, .readCA_60201_2, .readCA_60364, .readCA_60366, .readCA_7730,
  .readCA_7732]
end TaxLaw.SectionDecisionsEnactDrinkTaxesLaw
