import TaxLaw.DieselCostWindow

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

structure RecoveryInputs where
  domestic638 : Bool
  soundMethodAndExpectedSignificantIncrease : Bool
  immiscibleNonhydrocarbonDisplacement : Bool
  firstInjection : California.Date
  operatorFiledContinuingEngineerCertificate : Bool
  integralDepreciableProperty : Nat
  drillingElectable263c : Nat
  deductibleInjectant193 : Nat
  plantConstruction : Nat
  plantInUSNorthOf64 : Bool
  dailyPipelineBtu : Nat
  designatedPipeline : Bool
  sourceWellAlaskaNorthOf64OutsideRefuge : Bool
  environmentalPermits : Bool
  carbonDioxideInjectedIntoHydrocarbonFormation : Bool
  atRisk49Adjustment : Nat
  electedOut : Bool
  deriving Repr, ToJson, FromJson

def recoveryProject (x : RecoveryInputs) :=
  x.domestic638 && x.soundMethodAndExpectedSignificantIncrease && x.firstInjection.valid &&
    x.firstInjection.stamp > 19901231 && x.operatorFiledContinuingEngineerCertificate
def alaskaGas (x : RecoveryInputs) :=
  x.designatedPipeline && x.sourceWellAlaskaNorthOf64OutsideRefuge && x.environmentalPermits
def alaskaPlant (x : RecoveryInputs) :=
  x.plantInUSNorthOf64 && alaskaGas x && x.dailyPipelineBtu ≥ 2000000000000 &&
    x.carbonDioxideInjectedIntoHydrocarbonFormation
def recoveryCosts (x : RecoveryInputs) :=
  (if recoveryProject x then
    x.integralDepreciableProperty+x.drillingElectable263c+x.deductibleInjectant193 else 0) +
  (if alaskaPlant x then x.plantConstruction else 0) - x.atRisk49Adjustment
def recovery2025 (x : RecoveryInputs) :=
  if x.electedOut then 0 else Production.enhanced 5912 7448 (recoveryCosts x)

theorem all_costs_phased_out (x : RecoveryInputs) : recovery2025 x = 0 := by
  simp [recovery2025, Production.oil_phased_out]

def recoveryRows (x : RecoveryInputs) : CreditRows :=
  let p := recoveryProject x
  let plant := alaskaPlant x
  let c := recoveryCosts x
  let cents := fun (v : Nat) => clause True False (CreditEffect.cents v)
  [[money true (recovery2025 x), note (!x.electedOut) "Rate before price reduction is 15 percent of qualified cost."],
   [note true "Reference excess is at least $6. The entire credit is phased out."],
   [cents (7448-5912)],
   [money true 6],
   [cents 7448,note true "Apply the preceding §45K(d)(2)(C) price."],
   [cents 5912],
   [money true 28],
   [note true "Use the published 2025 factor of 2.1115."],
   [note true "Prior-year GNP implicit price deflator over 1990. Publish annually by April 1."],
   [note true "Apply project and Alaska gas treatment plant definitions independently."],
   [money true c],
   [money p x.integralDepreciableProperty],
   [note (p && x.integralDepreciableProperty > 0) "Integral project property."],
   [note (p && x.integralDepreciableProperty > 0) "Depreciation or substitute amortization allowable."],
   [money p x.drillingElectable263c],
   [note (p && x.drillingElectable263c > 0) "Intangible project drilling and development costs."],
   [note (p && x.drillingElectable263c > 0) "Eligible for §263(c) election."],
   [money p x.deductibleInjectant193],
   [money plant x.plantConstruction],
   [note x.plantInUSNorthOf64 "Plant north of latitude 64 N in the United States."],
   [clause (alaskaGas x) (x.dailyPipelineBtu < 2000000000000) (.count x.dailyPipelineBtu)],
   [note x.carbonDioxideInjectedIntoHydrocarbonFormation "CO2 disposition meets geological formation requirement."],
   [note true "Test project method, location, date and operator certification."],
   [note p "Qualified enhanced recovery project."],
   [note x.soundMethodAndExpectedSignificantIncrease "Sound tertiary recovery method expected to materially increase output."],
   [note x.domestic638 "Within §638(1) United States."],
   [clause (x.firstInjection.valid && x.firstInjection.stamp > 19901231) False (.date x.firstInjection)],
   [note x.operatorFiledContinuingEngineerCertificate "Operator filed petroleum engineer certificate of continuing qualification."],
   [money true x.atRisk49Adjustment],
   [note x.immiscibleNonhydrocarbonDisplacement "Method treated as tertiary for §193."],
   [note plant "Use Alaska gas definitions for the construction category."],
   [note (alaskaGas x) "Gas entering the §168(i)(16) pipeline."],
   [note x.sourceWellAlaskaNorthOf64OutsideRefuge "Alaska north of 64 N, excluding refuge and its continental shelf."],
   [note x.environmentalPermits "Meets state and federal environmental and permitting requirements."],
   [note (alaskaGas x) "Apply §613A(e)(2) gas definition."],
   [money true 0,note true "No deduction reduction from the phased-out credit."],
   [money true 0,note true "No basis reduction from the phased-out credit."],
   [note x.electedOut "Taxpayer elected out."],
   [note true "Election or revocation within three years from the unextended filing deadline."],
   [note x.electedOut "Use Treasury election procedures."]]

def treatmentPlant (capacity : Nat) : RecoveryInputs :=
  ⟨true,true,false,⟨1990,12,31⟩,true,100,200,100,3000,true,capacity,true,true,true,true,80,false⟩
theorem independent_alaska_route :
    recoveryCosts (treatmentPlant 2000000000000) = 2920 ∧
    recoveryCosts (treatmentPlant 1999999999999) = 0 ∧
    recovery2025 (treatmentPlant 2000000000000) = 0 := by decide +kernel

inductive DrillingAndRefining where
  | enhancedOil (facts : RecoveryInputs)
  | marginalProduction (facts : MarginalProduction)
  | lowSulfur (facts : DieselFacility)
  deriving Repr, ToJson, FromJson
def fuelProductionPlan : DrillingAndRefining → Plan CreditEffect
  | .enhancedOil x => ⟨"US:43",recoveryRows x⟩
  | .marginalProduction x => ⟨"US:45I",marginalRows x⟩
  | .lowSulfur x => ⟨"US:45H",dieselRows x⟩
abbrev fuelProductionRule := readPlan fuelProductionPlan
theorem fuelProduction_cases (k : String) (x : DrillingAndRefining) (v : Judgments CreditEffect) :
    resolve (fuelProductionRule k) x = some v ↔ permits (fuelProductionRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
