import TaxLaw.StateProcedureCompletingLocalRollCoverage
namespace TaxLaw.StateProcedureCompletingLocalRollLaw
open Lean
open TaxLaw.StateProcedureLaw

def examples : List (String × Given) := [
  ("procedure-ca-405",⟨.ca405,some true,.completingLocalRoll (.ca405 dualName)⟩),
  ("procedure-ca-610",⟨.ca610,some true,.completingLocalRoll (.ca610 dualName)⟩),
  ("procedure-ca-613",⟨.ca613,some true,.completingLocalRoll (.ca613 dualName)⟩),
  ("procedure-ca-602",⟨.ca602,some true,.completingLocalRoll (.ca602 ⟨true,23000000,8500000,1000000,0,600000,700000⟩)⟩),
  ("procedure-ca-606",⟨.ca606,some true,.completingLocalRoll (.ca606 (TaxLaw.CountyMarket.neighbors 49999 45000))⟩),
  ("procedure-ca-616",⟨.ca616,some true,.completingLocalRoll (.ca616 2025)⟩),
  ("procedure-ca-619",⟨.ca619,some true,.completingLocalRoll (.ca619 missingEnvelope)⟩),
  ("procedure-ca-620",⟨.ca620,some true,.completingLocalRoll (.ca620 missingEnvelope)⟩),
  ("procedure-ca-621",⟨.ca621,some true,.completingLocalRoll (.ca621 missingEnvelope)⟩),
  ("procedure-ca-619-2",⟨.ca619x2,some true,.completingLocalRoll (.ca619x2 {missingEnvelope with assessedItem := .personalSecured})⟩),
  ("procedure-ca-647",⟨.ca647,some true,.completingLocalRoll (.ca647 ⟨⟨2025,1,1⟩,some ⟨2024,12,14⟩,true,true,false,true,true⟩)⟩),
  ("procedure-ca-401-4",⟨.ca401x4,some true,.regulatedLocalAssets (.ca401x4 ⟨true,true,true,false,true,11700000,10500000⟩)⟩),
  ("procedure-ca-401-6",⟨.ca401x6,some true,.regulatedLocalAssets (.ca401x6 ⟨true,false,true,false,true,[190000,34000],[1800,3700],280000,275000,true,false⟩)⟩),
  ("procedure-ca-401-8",⟨.ca401x8,some true,.regulatedLocalAssets (.ca401x8 ⟨2025,[(1,740000,600000,false),(2,380000,200000,true)],[1],true,false,some 2⟩)⟩),
  ("procedure-ca-401-16",⟨.ca401x16,some true,.regulatedLocalAssets (.ca401x16 usedFixture)⟩),
  ("procedure-ca-401-20",⟨.ca401x20,some true,.regulatedLocalAssets (.ca401x20 reviewedAge)⟩),
  ("procedure-ca-402-1",⟨.ca402x1,some true,.evidenceOnGroundLease (.ca402x1 sharedHousing)⟩),
  ("procedure-ca-421",⟨.ca421,some true,.agriculturalInstruments (.ca421 ⟨restrictedSite (.habitat ⟨15000,10,true,true,true⟩),false,false,.waterfowl,true,true⟩)⟩),
  ("procedure-ca-422",⟨.ca422,some true,.agriculturalInstruments (.ca422 ⟨restrictedSite (.habitat ⟨15000,10,true,true,true⟩),false,false,.waterfowl,true,true⟩)⟩),
  ("procedure-ca-421-5",⟨.ca421x5,some true,.agriculturalInstruments (.ca421x5 ⟨restrictedSite .conservation10211,true,false,.plant,false,false⟩)⟩),
  ("procedure-ca-422-7",⟨.ca422x7,some true,.agriculturalInstruments (.ca422x7 cityGarden)⟩),
  ("procedure-ca-423",⟨.ca423,some true,.incomeAndNonrenewal (.ca423 orchardCash)⟩),
  ("procedure-ca-439-2",⟨.ca439x2,some true,.incomeAndNonrenewal (.ca439x2 restoredHall)⟩),
  ("procedure-ca-426",⟨.ca426,some true,.incomeAndNonrenewal (.ca426 expiringFarm)⟩),
  ("procedure-ca-439-3",⟨.ca439x3,some true,.incomeAndNonrenewal (.ca439x3 {expiringFarm with annual := restoredHall, notice := .byOwner, hearing50285 := true, yearsToExpiry := 3})⟩),
  ("procedure-ca-423-3",⟨.ca423x3,some true,.habitatAndRangeland (.ca423x3 (optedRange 2999))⟩),
  ("procedure-ca-423-7",⟨.ca423x7,some true,.habitatAndRangeland (.ca423x7 waterfowlClub)⟩),
  ("procedure-ca-423-8",⟨.ca423x8,some true,.habitatAndRangeland (.ca423x8 federalReserve)⟩),
  ("procedure-ca-423-5",⟨.ca423x5,some true,.productiveTimberIncome (.ca423x5 forestExample)⟩),
  ("procedure-ca-431",⟨.ca431,some true,.productionZoneValuation (.ca431 ⟨true,false,true,true,1,1,5,1,1,0,true,some ⟨1977,3,1⟩,some ⟨1978,3,1⟩⟩)⟩),
  ("procedure-ca-434-1",⟨.ca434x1,some true,.productionZoneValuation (.ca434x1 ⟨true,false,true,true,1,1,5,1,1,0,true,some ⟨1977,3,1⟩,some ⟨1978,3,1⟩⟩)⟩),
  ("procedure-ca-434-5",⟨.ca434x5,some true,.productionZoneValuation (.ca434x5 timberStarts)⟩),
  ("procedure-ca-435",⟨.ca435,some true,.productionZoneValuation (.ca435 {timberStarts with year := 2025, site := {timberStarts.site with inoperable434 := true}, harvest := []})⟩),
  ("procedure-ca-437",⟨.ca437,some true,.productionZoneValuation (.ca437 (true,230000000,140000,120))⟩)]
end TaxLaw.StateProcedureCompletingLocalRollLaw
