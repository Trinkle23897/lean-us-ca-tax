import TaxLaw.ReadingEveryParagraph
import TaxLaw.CleanEnergyCosts
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open PersonalCredit (BuildingWork)

inductive RetrofitClass where
 | insulation | window | door
 | heatingWaterPump | heatPump | centralAir | coveredWaterHeater | coveredFurnaceOrBoiler
 | biomass | oilBlend | panel | audit
 deriving Repr,FromJson,ToJson,DecidableEq

inductive EligibleFuel where
 | biodiesel40A | renewableDiesel40A | secondGeneration40 | transportation45Z | other
 deriving Repr,FromJson,ToJson,DecidableEq

structure PerformanceC where
  specifiedInsulationOrAirSealing : Bool := false
  meetsIECCPrescriptiveJanTwoYearsEarlier : Bool := false
  energyStarMostEfficientWindow : Bool := false
  energyStarDoor : Bool := false
  ceeHighestNonAdvancedAtJanuary1 : Bool := false
  coveredEnergySource : Bool := false
  biomassHeatForDwellingOrWater : Bool := false
  higherHeatingValueBps : Nat := 0
  energyStar2021Oil : Bool := false
  ratedFuel : EligibleFuel := .other
  blendByVolumeBps : Nat := 0
  compliesWithNationalElectricCode : Bool := false
  amps : Nat := 0
  linkedEnvelopeQualified : Bool := false
  linkedMachineAtoCAllowed : Bool := false
  actuallyEnablesOtherItem : Bool := false
  companionInService : Option California.Date := none
  electedLaterConsecutiveYearAndNoPriorCredit : Bool := false
  inspectionAndWrittenReport : Bool := false
  identifiesSignificantCostEffectiveImprovements : Bool := false
  qualifiedAuditorOrSupervisor : Bool := false
  returnHasAuditDocumentation : Bool := false
  deriving ToJson,FromJson,Repr

structure Manufacturer where
  secretaryAgreement : Bool
  agreesAssignCompliantID : Bool
  agreesLabelItems : Bool
  agreesPeriodicWrittenReports : Bool
  compliantIDAssignedToThisItem : Bool
  matchingIDReported : Bool
  matchingQMCodeReportedUnder2025Relief : Bool
  deriving Repr,FromJson,ToJson

def qualifiedManufacturer (m : Manufacturer) :=
   m.secretaryAgreement && m.agreesAssignCompliantID && m.agreesLabelItems && m.agreesPeriodicWrittenReports
def specifiedC (k : RetrofitClass) := k  !=  .insulation && k  !=  .audit
def reportedProduct (m : Manufacturer) :=
   qualifiedManufacturer m && ((m.compliantIDAssignedToThisItem && m.matchingIDReported) ||
      m.matchingQMCodeReportedUnder2025Relief)

structure ImproveHome where
  item : RetrofitClass
  placedOrAuditPaid : California.Date
  existingUSResidence : Bool
  manufacturedUnit : Bool
  federalManufacturedStandards : Bool
  mainHome : Bool
  owns : Bool
  fiveYearLifeExpected : Bool
  originalUseBySelf : Bool
  technical : PerformanceC
  maker : Manufacturer
  costsForThisDwelling : ImprovementCosts
  subsidizedEnergyFinancingWithinNet : Nat
  servesOtherDwelling : Bool
  otherOccupantsShareIfOnlyItem : Option Nat
  section26Available : Nat
  deriving Repr,ToJson,FromJson

def deemedYearC (x : ImproveHome) :=
  let year := x.placedOrAuditPaid.year
  match x.technical.companionInService with
  | none => year
  | some y =>
    if x.technical.electedLaterConsecutiveYearAndNoPriorCredit && year+1 == y.year
    then y.year else year

def companionAllowed (x : ImproveHome) :=
  x.technical.companionInService.any (fun d =>
    let year := x.placedOrAuditPaid.year
    d.valid && (d.year==year || (x.technical.electedLaterConsecutiveYearAndNoPriorCredit &&
       (d.year+1==year || year+1==d.year))))

def blendPass (s : PerformanceC) :=
  s.energyStar2021Oil && s.blendByVolumeBps≥2000 && s.blendByVolumeBps≤10000 && s.ratedFuel  !=  .other

def productC (x : ImproveHome) : BuildingWork :=
  let p := x.technical
  match x.item with
  | .insulation => .insulation | .window => .window | .door => .door
  | .heatingWaterPump | .heatPump => .pump
  | .biomass => .biomass p.higherHeatingValueBps
  | .panel => .panel p.amps (companionAllowed x && p.actuallyEnablesOtherItem &&
                                (p.linkedEnvelopeQualified || p.linkedMachineAtoCAllowed))
  | .audit => .audit
  | _ => .equipment

def specificationC (x : ImproveHome) :=
  let p := x.technical
  match x.item with
  | .insulation => p.specifiedInsulationOrAirSealing && p.meetsIECCPrescriptiveJanTwoYearsEarlier
  | .window => p.energyStarMostEfficientWindow
  | .door => p.energyStarDoor
  | .biomass => p.biomassHeatForDwellingOrWater
  | .oilBlend => blendPass p || p.ceeHighestNonAdvancedAtJanuary1
  | .panel => p.compliesWithNationalElectricCode
  | .centralAir => p.ceeHighestNonAdvancedAtJanuary1
  | .audit => p.inspectionAndWrittenReport && p.identifiesSignificantCostEffectiveImprovements &&
       p.qualifiedAuditorOrSupervisor && p.returnHasAuditDocumentation
  | _ => p.coveredEnergySource && p.ceeHighestNonAdvancedAtJanuary1

def regularEquipment (x : ImproveHome) :=
  !PersonalCredit.envelope (productC x) && x.item  !=  .audit

def dwellingC (x : ImproveHome) :=
  x.existingUSResidence && (!x.manufacturedUnit || x.federalManufacturedStandards)

def costsC (x : ImproveHome) : ImprovementCosts :=
  let c := x.costsForThisDwelling
  {c with
    onsiteOriginal := if regularEquipment x then c.onsiteOriginal else 0
    connections := if regularEquipment x then c.connections else 0
    priceAdjustmentsAndExcludedSubsidies := c.priceAdjustmentsAndExcludedSubsidies+x.subsidizedEnergyFinancingWithinNet}

def recordC (x : ImproveHome) :=
  let c := costsC x
  x.placedOrAuditPaid.valid && x.technical.companionInService.all (·.valid) &&
    (x.technical.companionInService.isNone || x.item  !=  .audit) &&
    c.interest.supported && c.nonbusinessBps≤10000 &&
    c.poolHotTubOrOtherFunction == 0 && c.priceAdjustmentsAndExcludedSubsidies ≤ c.system+c.onsiteOriginal+c.connections

def formC (x : ImproveHome) : PersonalCredit.Retrofit :=
  let inService := if deemedYearC x == x.placedOrAuditPaid.year
    then x.placedOrAuditPaid else x.technical.companionInService.getD x.placedOrAuditPaid
  ⟨productC x,inService,roundedRatio (costsC x).share,0,10000,
    recordC x && dwellingC x && (x.originalUseBySelf || x.item == .audit),
    x.mainHome,x.owns,x.fiveYearLifeExpected,specificationC x,reportedProduct x.maker⟩

theorem identification_binds_manufacturer (m : Manufacturer) :
    reportedProduct m ↔ qualifiedManufacturer m ∧
      ((m.compliantIDAssignedToThisItem ∧ m.matchingIDReported) ∨ m.matchingQMCodeReportedUnder2025Relief) := by
  simp [reportedProduct]
theorem envelope_labor (x : ImproveHome) (h : PersonalCredit.envelope (productC x)) :
    (costsC x).onsiteOriginal=0 ∧ (costsC x).connections=0 := by
  simp [regularEquipment,costsC,h]
end TaxLaw.HouseholdCreditsLaw
