import TaxLaw.FoodBankMonth
import TaxLaw.CaliforniaLinkedCredits

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open StateCreditLaw

def groupsOfDonation : Incentives.Food → Nat
  | .produce | .meat | .poultry | .eggs | .fish => 1
  | .other => 0 | _ => 2

def foodReceiptRows (corp : Bool) (f : FoodMonth) : List Finding :=
  let g := f.donor
  let t := foodCalculation f
  let z := utilization f.yearBeginning
  let period := f.yearBeginning ≥ 2020 && f.yearBeginning < 2032
  let value := sameMonth f
  let p := value.getD (0,1)
  let doc := t.map (·.documents)
  let item := fun k => countIf (period && g.item == k) g.declaredUnits
  let additional := if corp then [] else
    [countIf z.legislativeDueDate.isSome (z.legislativeDueDate.getD 0) ++
       instructionIf z.includeValueCountyMonth "FTB reports both credits by value, origin county and month.",
     instructionIf z.bothCreditsUnderGov9795 "Submit under Government Code §9795.",dateIf true ⟨2031,1,1⟩]
  [stateCreditBasis corp ++ optionalAmount (t.map (·.beforeCapacity.earned)) ++
     reviewIf t.isNone "Resolve grade, market data, entry facts or pre-2020 law.",
   instructionIf period "Use statutory grade and producer definitions.",
   countIf (period && groupsOfDonation g.item != 0) g.declaredUnits,
   instructionIf (period && groupsOfDonation g.item == 1) "Food and Agricultural Code classification.",
   item .produce,item .meat,item .poultry,item .eggs,item .fish,
   instructionIf (period && groupsOfDonation g.item == 2) "Listed food under Health and Safety Code.",
   item .rice,item .beans,item .processedProduceOrPureJuice,item .dairy,item .formula,
   item .vegetableOrOliveOil,item .soupSauceSalsa,item .breadPasta,item .cannedMeatSeafood,
   instructionIf (period && g.plantManageHarvest) "Plant, manage and harvest route.",
   instructionIf (period && g.otherwiseGrowsRaisesHarvestsPacksProcesses && !g.retailer) "Other nonretail producer route.",
   instructionIf (period && g.retailer) "Primarily retail. Second producer route unavailable.",
   shareIf (period && !g.similarSales.isEmpty && value.isSome) p.1 (100*p.2),
   shareIf (period && g.similarSales.isEmpty && value.isSome) p.1 (100*p.2),
   optionalAmount (t.map (·.beforeCapacity.reductionOfDeductibleCosts)),
   receiptOnDonation doc ++ instructionIf (doc.any (·.donorProvidesOriginAndValue)) "Provide origin and qualified value.",
   instructionIf (f.claimed && !g.timelyOriginal) "Deny untimely or amended claim.",
   awardUse (t.map (·.current)) (some 7)] ++ additional ++ [dateIf true ⟨2032,12,1⟩,dateIf true ⟨2020,1,1⟩]

theorem different_grade_defeats_region_fallback :
    (foodCalculation (foodMonth false false false)).isSome = true ∧
    (foodCalculation (foodMonth false false true)).isSome = false := by decide +kernel
end TaxLaw.CorporateEarningsLaw
