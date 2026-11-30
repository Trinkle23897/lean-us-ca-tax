import TaxLaw.StateProcedureCompletingLocalRollRules
namespace TaxLaw.StateProcedureCompletingLocalRollLaw
open Lean
open TaxLaw.StateProcedureLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def completingLocalRollCode : CompletingLocalRollQuestion → Code
  | .ca405 .. => .ca405
  | .ca610 .. => .ca610
  | .ca613 .. => .ca613
  | .ca602 .. => .ca602
  | .ca606 .. => .ca606
  | .ca616 .. => .ca616
  | .ca619 .. => .ca619
  | .ca620 .. => .ca620
  | .ca621 .. => .ca621
  | .ca619x2 .. => .ca619x2
  | .ca647 .. => .ca647

theorem completingLocalRoll_every_paragraph (x : CompletingLocalRollQuestion) :
    coveredRows (completingLocalRollPlan x) (completingLocalRollCode x).words ∧
    consequence ⟨completingLocalRollCode x,some true,.completingLocalRoll x⟩ = .effect (.completingLocalRoll (decidePlan (completingLocalRollPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def regulatedLocalAssetsCode : RegulatedLocalAssetsQuestion → Code
  | .ca401x4 .. => .ca401x4
  | .ca401x6 .. => .ca401x6
  | .ca401x8 .. => .ca401x8
  | .ca401x16 .. => .ca401x16
  | .ca401x20 .. => .ca401x20

theorem regulatedLocalAssets_every_paragraph (x : RegulatedLocalAssetsQuestion) :
    coveredRows (regulatedLocalAssetsPlan x) (regulatedLocalAssetsCode x).words ∧
    consequence ⟨regulatedLocalAssetsCode x,some true,.regulatedLocalAssets x⟩ = .effect (.regulatedLocalAssets (decidePlan (regulatedLocalAssetsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def evidenceOnGroundLeaseCode : EvidenceOnGroundLeaseQuestion → Code
  | .ca402x1 .. => .ca402x1

theorem evidenceOnGroundLease_every_paragraph (x : EvidenceOnGroundLeaseQuestion) :
    coveredRows (evidenceOnGroundLeasePlan x) (evidenceOnGroundLeaseCode x).words ∧
    consequence ⟨evidenceOnGroundLeaseCode x,some true,.evidenceOnGroundLease x⟩ = .effect (.evidenceOnGroundLease (decidePlan (evidenceOnGroundLeasePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def agriculturalInstrumentsCode : AgriculturalInstrumentsQuestion → Code
  | .ca421 .. => .ca421
  | .ca422 .. => .ca422
  | .ca421x5 .. => .ca421x5
  | .ca422x7 .. => .ca422x7

theorem agriculturalInstruments_every_paragraph (x : AgriculturalInstrumentsQuestion) :
    coveredRows (agriculturalInstrumentsPlan x) (agriculturalInstrumentsCode x).words ∧
    consequence ⟨agriculturalInstrumentsCode x,some true,.agriculturalInstruments x⟩ = .effect (.agriculturalInstruments (decidePlan (agriculturalInstrumentsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def incomeAndNonrenewalCode : IncomeAndNonrenewalQuestion → Code
  | .ca423 .. => .ca423
  | .ca439x2 .. => .ca439x2
  | .ca426 .. => .ca426
  | .ca439x3 .. => .ca439x3

theorem incomeAndNonrenewal_every_paragraph (x : IncomeAndNonrenewalQuestion) :
    coveredRows (incomeAndNonrenewalPlan x) (incomeAndNonrenewalCode x).words ∧
    consequence ⟨incomeAndNonrenewalCode x,some true,.incomeAndNonrenewal x⟩ = .effect (.incomeAndNonrenewal (decidePlan (incomeAndNonrenewalPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def habitatAndRangelandCode : HabitatAndRangelandQuestion → Code
  | .ca423x3 .. => .ca423x3
  | .ca423x7 .. => .ca423x7
  | .ca423x8 .. => .ca423x8

theorem habitatAndRangeland_every_paragraph (x : HabitatAndRangelandQuestion) :
    coveredRows (habitatAndRangelandPlan x) (habitatAndRangelandCode x).words ∧
    consequence ⟨habitatAndRangelandCode x,some true,.habitatAndRangeland x⟩ = .effect (.habitatAndRangeland (decidePlan (habitatAndRangelandPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def productiveTimberIncomeCode : ProductiveTimberIncomeQuestion → Code
  | .ca423x5 .. => .ca423x5

theorem productiveTimberIncome_every_paragraph (x : ProductiveTimberIncomeQuestion) :
    coveredRows (productiveTimberIncomePlan x) (productiveTimberIncomeCode x).words ∧
    consequence ⟨productiveTimberIncomeCode x,some true,.productiveTimberIncome x⟩ = .effect (.productiveTimberIncome (decidePlan (productiveTimberIncomePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def productionZoneValuationCode : ProductionZoneValuationQuestion → Code
  | .ca431 .. => .ca431
  | .ca434x1 .. => .ca434x1
  | .ca434x5 .. => .ca434x5
  | .ca435 .. => .ca435
  | .ca437 .. => .ca437

theorem productionZoneValuation_every_paragraph (x : ProductionZoneValuationQuestion) :
    coveredRows (productionZoneValuationPlan x) (productionZoneValuationCode x).words ∧
    consequence ⟨productionZoneValuationCode x,some true,.productionZoneValuation x⟩ = .effect (.productionZoneValuation (decidePlan (productionZoneValuationPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .ca405 => interpretationOf library completingLocalRollCode completingLocalRollPlan
      .completingLocalRoll .completingLocalRoll completingLocalRoll_every_paragraph (.ca405 dualName)
  | .ca610 => interpretationOf library completingLocalRollCode completingLocalRollPlan
      .completingLocalRoll .completingLocalRoll completingLocalRoll_every_paragraph (.ca610 dualName)
  | .ca613 => interpretationOf library completingLocalRollCode completingLocalRollPlan
      .completingLocalRoll .completingLocalRoll completingLocalRoll_every_paragraph (.ca613 dualName)
  | .ca602 => interpretationOf library completingLocalRollCode completingLocalRollPlan
      .completingLocalRoll .completingLocalRoll completingLocalRoll_every_paragraph (.ca602 ⟨true,23000000,8500000,1000000,0,600000,700000⟩)
  | .ca606 => interpretationOf library completingLocalRollCode completingLocalRollPlan
      .completingLocalRoll .completingLocalRoll completingLocalRoll_every_paragraph (.ca606 (TaxLaw.CountyMarket.neighbors 49999 45000))
  | .ca616 => interpretationOf library completingLocalRollCode completingLocalRollPlan
      .completingLocalRoll .completingLocalRoll completingLocalRoll_every_paragraph (.ca616 2025)
  | .ca619 => interpretationOf library completingLocalRollCode completingLocalRollPlan
      .completingLocalRoll .completingLocalRoll completingLocalRoll_every_paragraph (.ca619 missingEnvelope)
  | .ca620 => interpretationOf library completingLocalRollCode completingLocalRollPlan
      .completingLocalRoll .completingLocalRoll completingLocalRoll_every_paragraph (.ca620 missingEnvelope)
  | .ca621 => interpretationOf library completingLocalRollCode completingLocalRollPlan
      .completingLocalRoll .completingLocalRoll completingLocalRoll_every_paragraph (.ca621 missingEnvelope)
  | .ca619x2 => interpretationOf library completingLocalRollCode completingLocalRollPlan
      .completingLocalRoll .completingLocalRoll completingLocalRoll_every_paragraph (.ca619x2 {missingEnvelope with assessedItem := .personalSecured})
  | .ca647 => interpretationOf library completingLocalRollCode completingLocalRollPlan
      .completingLocalRoll .completingLocalRoll completingLocalRoll_every_paragraph (.ca647 ⟨⟨2025,1,1⟩,some ⟨2024,12,14⟩,true,true,false,true,true⟩)
  | .ca401x4 => interpretationOf library regulatedLocalAssetsCode regulatedLocalAssetsPlan
      .regulatedLocalAssets .regulatedLocalAssets regulatedLocalAssets_every_paragraph (.ca401x4 ⟨true,true,true,false,true,11700000,10500000⟩)
  | .ca401x6 => interpretationOf library regulatedLocalAssetsCode regulatedLocalAssetsPlan
      .regulatedLocalAssets .regulatedLocalAssets regulatedLocalAssets_every_paragraph (.ca401x6 ⟨true,false,true,false,true,[190000,34000],[1800,3700],280000,275000,true,false⟩)
  | .ca401x8 => interpretationOf library regulatedLocalAssetsCode regulatedLocalAssetsPlan
      .regulatedLocalAssets .regulatedLocalAssets regulatedLocalAssets_every_paragraph (.ca401x8 ⟨2025,[(1,740000,600000,false),(2,380000,200000,true)],[1],true,false,some 2⟩)
  | .ca401x16 => interpretationOf library regulatedLocalAssetsCode regulatedLocalAssetsPlan
      .regulatedLocalAssets .regulatedLocalAssets regulatedLocalAssets_every_paragraph (.ca401x16 usedFixture)
  | .ca401x20 => interpretationOf library regulatedLocalAssetsCode regulatedLocalAssetsPlan
      .regulatedLocalAssets .regulatedLocalAssets regulatedLocalAssets_every_paragraph (.ca401x20 reviewedAge)
  | .ca402x1 => interpretationOf library evidenceOnGroundLeaseCode evidenceOnGroundLeasePlan
      .evidenceOnGroundLease .evidenceOnGroundLease evidenceOnGroundLease_every_paragraph (.ca402x1 sharedHousing)
  | .ca421 => interpretationOf library agriculturalInstrumentsCode agriculturalInstrumentsPlan
      .agriculturalInstruments .agriculturalInstruments agriculturalInstruments_every_paragraph (.ca421 ⟨restrictedSite (.habitat ⟨15000,10,true,true,true⟩),false,false,.waterfowl,true,true⟩)
  | .ca422 => interpretationOf library agriculturalInstrumentsCode agriculturalInstrumentsPlan
      .agriculturalInstruments .agriculturalInstruments agriculturalInstruments_every_paragraph (.ca422 ⟨restrictedSite (.habitat ⟨15000,10,true,true,true⟩),false,false,.waterfowl,true,true⟩)
  | .ca421x5 => interpretationOf library agriculturalInstrumentsCode agriculturalInstrumentsPlan
      .agriculturalInstruments .agriculturalInstruments agriculturalInstruments_every_paragraph (.ca421x5 ⟨restrictedSite .conservation10211,true,false,.plant,false,false⟩)
  | .ca422x7 => interpretationOf library agriculturalInstrumentsCode agriculturalInstrumentsPlan
      .agriculturalInstruments .agriculturalInstruments agriculturalInstruments_every_paragraph (.ca422x7 cityGarden)
  | .ca423 => interpretationOf library incomeAndNonrenewalCode incomeAndNonrenewalPlan
      .incomeAndNonrenewal .incomeAndNonrenewal incomeAndNonrenewal_every_paragraph (.ca423 orchardCash)
  | .ca439x2 => interpretationOf library incomeAndNonrenewalCode incomeAndNonrenewalPlan
      .incomeAndNonrenewal .incomeAndNonrenewal incomeAndNonrenewal_every_paragraph (.ca439x2 restoredHall)
  | .ca426 => interpretationOf library incomeAndNonrenewalCode incomeAndNonrenewalPlan
      .incomeAndNonrenewal .incomeAndNonrenewal incomeAndNonrenewal_every_paragraph (.ca426 expiringFarm)
  | .ca439x3 => interpretationOf library incomeAndNonrenewalCode incomeAndNonrenewalPlan
      .incomeAndNonrenewal .incomeAndNonrenewal incomeAndNonrenewal_every_paragraph (.ca439x3 {expiringFarm with annual := restoredHall, notice := .byOwner, hearing50285 := true, yearsToExpiry := 3})
  | .ca423x3 => interpretationOf library habitatAndRangelandCode habitatAndRangelandPlan
      .habitatAndRangeland .habitatAndRangeland habitatAndRangeland_every_paragraph (.ca423x3 (optedRange 2999))
  | .ca423x7 => interpretationOf library habitatAndRangelandCode habitatAndRangelandPlan
      .habitatAndRangeland .habitatAndRangeland habitatAndRangeland_every_paragraph (.ca423x7 waterfowlClub)
  | .ca423x8 => interpretationOf library habitatAndRangelandCode habitatAndRangelandPlan
      .habitatAndRangeland .habitatAndRangeland habitatAndRangeland_every_paragraph (.ca423x8 federalReserve)
  | .ca423x5 => interpretationOf library productiveTimberIncomeCode productiveTimberIncomePlan
      .productiveTimberIncome .productiveTimberIncome productiveTimberIncome_every_paragraph (.ca423x5 forestExample)
  | .ca431 => interpretationOf library productionZoneValuationCode productionZoneValuationPlan
      .productionZoneValuation .productionZoneValuation productionZoneValuation_every_paragraph (.ca431 ⟨true,false,true,true,1,1,5,1,1,0,true,some ⟨1977,3,1⟩,some ⟨1978,3,1⟩⟩)
  | .ca434x1 => interpretationOf library productionZoneValuationCode productionZoneValuationPlan
      .productionZoneValuation .productionZoneValuation productionZoneValuation_every_paragraph (.ca434x1 ⟨true,false,true,true,1,1,5,1,1,0,true,some ⟨1977,3,1⟩,some ⟨1978,3,1⟩⟩)
  | .ca434x5 => interpretationOf library productionZoneValuationCode productionZoneValuationPlan
      .productionZoneValuation .productionZoneValuation productionZoneValuation_every_paragraph (.ca434x5 timberStarts)
  | .ca435 => interpretationOf library productionZoneValuationCode productionZoneValuationPlan
      .productionZoneValuation .productionZoneValuation productionZoneValuation_every_paragraph (.ca435 {timberStarts with year := 2025, site := {timberStarts.site with inoperable434 := true}, harvest := []})
  | .ca437 => interpretationOf library productionZoneValuationCode productionZoneValuationPlan
      .productionZoneValuation .productionZoneValuation productionZoneValuation_every_paragraph (.ca437 (true,230000000,140000,120))

def catalog : List Code := [
  .ca405, .ca610, .ca613, .ca602, .ca606,
  .ca616, .ca619, .ca620, .ca621, .ca619x2,
  .ca647, .ca401x4, .ca401x6, .ca401x8, .ca401x16,
  .ca401x20, .ca402x1, .ca421, .ca422, .ca421x5,
  .ca422x7, .ca423, .ca439x2, .ca426, .ca439x3,
  .ca423x3, .ca423x7, .ca423x8, .ca423x5, .ca431,
  .ca434x1, .ca434x5, .ca435, .ca437]
end TaxLaw.StateProcedureCompletingLocalRollLaw
