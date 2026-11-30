import TaxLaw.ReadingEveryParagraph
import TaxLaw.OccupiedHomeCredit
import TaxLaw.CleanResidentialSystems
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
inductive Insulation where
 | efficientDwelling (item : ImproveHome)
 deriving Repr,ToJson,FromJson

def efficiencyPlan : Insulation → Plan CleanCreditAnswer
 | .efficientDwelling x =>
   let year := deemedYearC x
   let valid := recordC x
   let p := x.technical
   let k := x.item
   let charges := costsC x
   let cost := PersonalCredit.expenseC (formC x)
   let wrap := PersonalCredit.envelope (productC x)
   let audit := k == .audit
   let machine := regularEquipment x
   let panel := k == .panel
   let bio := k == .biomass
   let oil := k == .oilBlend
   let ceeItem := machine && !bio && !panel
   let identified := specifiedC k
   let thermal := p.higherHeatingValueBps≥7500 && p.higherHeatingValueBps≤10000
   let high := k == .heatPump || k == .heatingWaterPump || bio
   ⟨"US:25C",[
    [clause valid False (.amount (appliedC x)),
     clause (¬valid) False .needsReview],
    [clause wrap False (.amount cost)],
    [clause machine False (.amount cost)],
    [clause audit False (.amount cost)],
    [clause (¬high) False (.amount 1200)],
    [clause machine high (.amount 600)],
    [clause (k = .window) False (.amount 600)],
    [clause (k = .door) False (.guidance "Limit each door and the combined annual door credit.")],
    [clause (k = .door) False (.amount 250)],
    [clause (k = .door) False (.amount 500)],
    [clause high False (.amount 2000)],
    [clause audit False (.amount 150)],
    [clause (audit ∧ ¬p.returnHasAuditDocumentation) False (.amount 0)],
    [clause True False (.meets (wrap))],
    [clause wrap False (.meets (passC x))],
    [clause wrap False (.meets (dwellingC x && x.owns && x.mainHome))],
    [clause wrap False (.meets (x.originalUseBySelf))],
    [clause wrap False (.meets (x.fiveYearLifeExpected))],
    [clause wrap False (.meets (specificationC x))],
    [clause (k = .window) False (.meets (p.energyStarMostEfficientWindow))],
    [clause (k = .door) False (.meets (p.energyStarDoor))],
    [clause (k = .insulation) False (.meets (p.meetsIECCPrescriptiveJanTwoYearsEarlier))],
    [clause True False (.meets (wrap))],
    [clause (k = .insulation) False (.meets (p.specifiedInsulationOrAirSealing))],
    [clause True False (.meets (k == .window))],
    [clause True False (.meets (k == .door))],
    [clause x.manufacturedUnit False (.meets (x.federalManufacturedStandards))],
    [clause True False (.meets (machine))],
    [clause machine False (.meets (passC x))],
    [clause machine False (.meets (dwellingC x))],
    [clause machine False (.meets (x.originalUseBySelf))],
    [clause machine False (.amount (charges.onsiteOriginal+charges.connections))],
    [clause machine False (.meets (specificationC x))],
    [clause ceeItem False (.meets (p.ceeHighestNonAdvancedAtJanuary1))],
    [clause (k = .heatingWaterPump) False (.meets (specificationC x))],
    [clause (k = .heatPump) False (.meets (specificationC x))],
    [clause (k = .centralAir) False (.meets (specificationC x))],
    [clause (k = .coveredWaterHeater) False (.meets (specificationC x))],
    [clause (k = .coveredFurnaceOrBoiler ∨ oil) False (.meets (p.ceeHighestNonAdvancedAtJanuary1 && (oil || p.coveredEnergySource)))],
    [clause bio False (.meets (p.biomassHeatForDwellingOrWater && thermal))],
    [clause bio False (.meets (dwellingC x && p.biomassHeatForDwellingOrWater))],
    [clause bio False (.meets (thermal))],
    [clause oil False (.meets (blendPass p))],
    [clause oil False (.meets (p.energyStar2021Oil))],
    [clause oil False (.meets (p.ratedFuel  !=  .other && p.blendByVolumeBps≥2000 && p.blendByVolumeBps≤10000))],
    [clause panel False (.meets (passC x))],
    [clause panel False (.meets (p.compliesWithNationalElectricCode))],
    [clause panel False (.meets (p.amps≥200))],
    [clause panel False (.meets (companionAllowed x && (p.linkedEnvelopeQualified || p.linkedMachineAtoCAllowed))),
     clause panel False (.dated (formC x).inService)],
    [clause panel False (.meets (p.linkedEnvelopeQualified))],
    [clause panel False (.meets (p.linkedMachineAtoCAllowed))],
    [clause panel False (.meets (p.actuallyEnablesOtherItem))],
    [clause oil False (.meets (p.ratedFuel  !=  .other))],
    [clause oil False (.meets (p.ratedFuel == .biodiesel40A || p.ratedFuel == .renewableDiesel40A))],
    [clause oil False (.meets (p.ratedFuel == .secondGeneration40))],
    [clause oil False (.meets (p.ratedFuel == .transportation45Z))],
    [clause audit False (.meets (p.inspectionAndWrittenReport && dwellingC x && x.mainHome))],
    [clause audit False (.meets (p.identifiesSignificantCostEffectiveImprovements))],
    [clause audit False (.meets (p.qualifiedAuditorOrSupervisor))],
    [clause True False (.guidance "Use §25D(e)(4)-(8) principles, multi-dwelling rules and subsidized financing restriction.")],
    [clause valid False (.fraction charges.share),
     clause x.otherOccupantsShareIfOnlyItem.isSome False (.amount (earnedC x))],
    [clause x.servesOtherDwelling False (.guidance "Serving another dwelling alone cannot disqualify this property.")],
    [clause (valid ∧ x.servesOtherDwelling) False (.amount (earnedC x))],
    [clause True False (.amount x.subsidizedEnergyFinancingWithinNet)],
    [clause (valid ∧ ¬audit ∧ appliedC x>0) False (.basisReduction (appliedC x))],
    [clause (identified ∧ year = 2025) (reportedProduct x.maker) (.amount 0)],
    [clause identified False (.meets (qualifiedManufacturer x.maker))],
    [clause identified False (.meets (reportedProduct x.maker))],
    [clause identified False (.meets (qualifiedManufacturer x.maker && x.maker.compliantIDAssignedToThisItem))],
    [clause identified False (.meets (qualifiedManufacturer x.maker))],
    [clause identified False (.meets (x.maker.agreesAssignCompliantID))],
    [clause identified False (.meets (x.maker.agreesLabelItems))],
    [clause identified False (.meets (x.maker.agreesPeriodicWrittenReports))],
    [clause True False (.meets (identified))],
    [clause (year>2025) False (.amount 0)]]⟩


abbrev InsulationOutcome := Judgments CleanCreditAnswer
abbrev efficiencyItemRule := readPlan efficiencyPlan

theorem efficiencyItem_cases (k : String) (x : Insulation) (v : InsulationOutcome) :
    resolve (efficiencyItemRule k) x=some v ↔ permits (efficiencyItemRule k) x v :=
  prescribed_effect (efficiencyItemRule k) x v
end TaxLaw.HouseholdCreditsLaw
