import TaxLaw.CheckCorporateSalesDates
import TaxLaw.CleanFuelSale
import TaxLaw.CheckCorporateTaxYearForeignEnergy

namespace TaxLaw.CheckCorporate.FuelTransitions
open Lean StatutoryCheck
open California (Date)
open BusinessCreditsLaw ForeignEnergyLimits

namespace Farm

structure Facts where
  sale : Date
  purpose : FuelBuyerUse
  casualOffFarmProduction : Bool
  agriBiodieselProducedBySellerOrUser : Bool
  registeredProducer : Bool
  producedOrUsedWithinUSIncludingPossessions : Bool
  allInputsFromUSMexicoCanada : Bool
  peakAnnualCapacityMaximum : Nat
  earlierIRSFormGallons : Nat
  earlierLiteralWindowGallons : Nat
  lot : Nat
  benefit6426Or6427eCents : Nat
  deriving Repr, ToJson, FromJson

structure Result where
  form8864Cents : Nat
  literalWindowCents : Nat
  statutoryWindowRequiresReconciliation : Bool
  deriving Repr, DecidableEq, ToJson

def purposeOk (x : Facts) := x.purpose != .other && (x.purpose != .mixBusiness || !x.casualOffFarmProduction)
def produce (x : Facts) :=
  purposeOk x && x.agriBiodieselProducedBySellerOrUser && x.registeredProducer &&
    x.producedOrUsedWithinUSIncludingPossessions
def rate (x : Facts) := Production.perGallon
  ⟨x.sale,x.lot,produce x,x.peakAnnualCapacityMaximum,x.earlierIRSFormGallons,
   x.allInputsFromUSMexicoCanada,false,false,false,0,true⟩
def Rate (x : Facts) (v : Nat) :=
  if produce x ∧ x.peakAnnualCapacityMaximum ≤ 60000000 then
    if x.sale.stamp < 20250701 then v = 10
    else if x.allInputsFromUSMexicoCanada then v = 20 else v = 0
  else v = 0
theorem cents (x : Facts) (v : Nat) : rate x = v ↔ Rate x v := by
  simp [rate,Production.perGallon,Rate]
  grind

def net (x : Facts) (earlier v : Nat) :=
  min x.lot (15000000-earlier)*v - x.benefit6426Or6427eCents

def sample : Facts :=
  ⟨⟨2025,7,1⟩,.retailToTank,false,true,true,true,true,60000000,14999000,14998000,1500,0⟩

def valid (x : Facts) : Bool :=
  salesYear x.sale && x.earlierIRSFormGallons ≤ 15000000 &&
    x.earlierLiteralWindowGallons ≤ x.earlierIRSFormGallons

def missing := "2025 sale/use date and prior allocated volume under each reading"

def result (x : Facts) : Result :=
  let a := net x x.earlierIRSFormGallons (rate x)
  let b := if x.sale.stamp < 20250701 then 0 else net x x.earlierLiteralWindowGallons (rate x)
  ⟨a,b,a != b⟩

def Terms (x : Facts) (z : Result) : Prop :=
  ∃ v, Rate x v ∧ z.form8864Cents = net x x.earlierIRSFormGallons v ∧
    (x.sale.stamp < 20250701 → z.literalWindowCents = 0) ∧
    (x.sale.stamp ≥ 20250701 → z.literalWindowCents = net x x.earlierLiteralWindowGallons v) ∧
    (z.statutoryWindowRequiresReconciliation ↔ z.literalWindowCents ≠ z.form8864Cents)

theorem effect (x : Facts) (z : Result) : result x = z ↔ Terms x z := by
  cases z
  simp [Terms,result,←cents]
  grind

def run (x : Facts) :=
  requireFacts (valid x) missing
    (assess true false (result x))

def Law (x : Facts) (y : Outcome Result) :=
  Supported (valid x) missing
    (Determination True False (Terms x) y) y

theorem agrees (x : Facts) (y : Outcome Result) : run x = y ↔ Law x y := by
  apply supported Iff.rfl
  exact determines (by simp) (by simp) (effect x) y

def regime : Rule := rule Law run agrees sample
theorem volume_conflict_survives_july :
    result sample = ⟨20000,30000,true⟩ ∧
    result {sample with allInputsFromUSMexicoCanada := false} = ⟨0,0,false⟩ := by decide +kernel

end Farm


namespace Mixture

structure Facts where
  saleOrUse : Date
  qualifiedMixtureAndCertification40B : Bool
  qualifiedGallons : Nat
  allowable45ZIgnoringA1A : Nat
  overlapAlreadyPaidOrAllowedAsOfJuly4 : Nat
  certifiedReductionPercent : Nat
  deriving Repr, ToJson, FromJson

def sample : Facts := ⟨⟨2025,7,3⟩,true,1000,700,250,70⟩

def valid (x : Facts) : Bool :=
  salesYear x.saleOrUse && x.allowable45ZIgnoringA1A ≤ x.qualifiedGallons &&
    x.overlapAlreadyPaidOrAllowedAsOfJuly4 ≤ x.allowable45ZIgnoringA1A

def missing := "2025 qualified gallons, overlap and amount previously paid or allowed"

def result (x : Facts) : Nat :=
  let saved := if x.saleOrUse.stamp < 20250704 then x.overlapAlreadyPaidOrAllowedAsOfJuly4 else 0
  (x.qualifiedGallons-x.allowable45ZIgnoringA1A+saved) * (125+min 50 (x.certifiedReductionPercent-50))

def Terms (x : Facts) (z : Nat) : Prop :=
  let ordinary := x.qualifiedGallons-x.allowable45ZIgnoringA1A
  let rate := min 175 (125+(x.certifiedReductionPercent-50))
  if x.saleOrUse.stamp ≥ 20250704 then z = rate*ordinary
  else z = rate*(ordinary+x.overlapAlreadyPaidOrAllowedAsOfJuly4)

theorem effect (x : Facts) (z : Nat) : result x = z ↔ Terms x z := by
  have h : 125 + min 50 (x.certifiedReductionPercent-50) = min 175 (125+(x.certifiedReductionPercent-50)) := by omega
  simp [result,Terms,h]
  grind

def run (x : Facts) :=
  requireFacts (valid x) missing
    (assess (x.qualifiedMixtureAndCertification40B && x.saleOrUse.stamp ≤ 20250930 &&
      x.certifiedReductionPercent ≥ 50) false (result x))

def Law (x : Facts) (y : Outcome Nat) :=
  Supported (valid x) missing
    (Determination (x.certifiedReductionPercent ≥ 50 ∧ x.qualifiedMixtureAndCertification40B ∧ x.saleOrUse.stamp ≤ 20250930) False (Terms x) y) y

theorem agrees (x : Facts) (y : Outcome Nat) : run x = y ↔ Law x y := by
  apply supported Iff.rfl
  exact determines (by simp; grind) (by simp) (effect x) y

def regime : Rule := rule Law run agrees sample
theorem old_claim_partial :
    run sample = .ordinary 79750 ∧
    run {sample with saleOrUse := ⟨2025,7,4⟩} = .ordinary 43500 ∧
    run {sample with saleOrUse := ⟨2025,10,1⟩} = .outside := by decide +kernel

end Mixture


namespace Registration

structure Facts where
  onDate : Date
  required4041Or4081 : Bool
  producesOrImportsBiodieselAlcoholOrSAF : Bool
  producesSecondGenerationBiofuel : Bool
  producesEligible45ZFuel : Bool
  requiredToReportUnderD : Bool
  reportableInAnyOneMonth : Nat
  deriving Repr, ToJson, FromJson

structure Result where
  registrationUnderA1 : Bool
  electronicReportRequired : Bool
  deriving Repr, DecidableEq, ToJson

def valid (x : Facts) : Bool :=
  salesYear x.onDate

def missing := "2025 activity date"

def result (x : Facts) : Result :=
  ⟨x.required4041Or4081 || x.producesOrImportsBiodieselAlcoholOrSAF ||
   x.producesSecondGenerationBiofuel || (x.onDate.year > 2024 && x.producesEligible45ZFuel),
   x.requiredToReportUnderD && x.reportableInAnyOneMonth ≥ 25⟩

def Terms (x : Facts) (z : Result) : Prop :=
  (z.registrationUnderA1 ↔ x.producesEligible45ZFuel ∧ x.onDate.year ≥ 2025 ∨
    x.producesOrImportsBiodieselAlcoholOrSAF ∨ x.producesSecondGenerationBiofuel ∨ x.required4041Or4081) ∧
  (z.electronicReportRequired ↔ x.reportableInAnyOneMonth > 24 ∧ x.requiredToReportUnderD)

theorem effect (x : Facts) (z : Result) : result x = z ↔ Terms x z := by
  cases z; simp [Terms,result]; grind

def run (x : Facts) :=
  requireFacts (valid x) missing
    (assess true false (result x))

def Law (x : Facts) (y : Outcome Result) :=
  Supported (valid x) missing
    (Determination True False (Terms x) y) y

theorem agrees (x : Facts) (y : Outcome Result) : run x = y ↔ Law x y := by
  apply supported Iff.rfl
  exact determines (by simp) (by simp) (effect x) y

def regime : Rule := rule Law run agrees ⟨⟨2025,1,1⟩,false,false,false,true,true,25⟩


end Registration


namespace Clean

structure Facts where
  taxpayer : Year
  production : Date
  sale : Date
  producedInUSAtTransportationFacility : Bool
  duplicateHydrogenOr45QFacility : Bool
  registeredAtProduction : Bool
  suitableVehicleOrAircraftFuel : Bool
  disqualifyingCoprocessing : Bool
  madeFrom45ZCreditableFuel : Bool
  unrelatedOrConsolidatedQualifyingResale : Bool
  ultimateUse : FuelBuyerUse
  aviation : AircraftFuel
  wageAndTrainingMet : Bool
  annualLifecycleRateThousandths : Int
  allocableGallons : Nat
  deriving Repr, ToJson, FromJson

def qualifying (x : Facts) := x.producedInUSAtTransportationFacility && !x.duplicateHydrogenOr45QFacility &&
  x.registeredAtProduction && x.suitableVehicleOrAircraftFuel && !x.disqualifyingCoprocessing &&
  !x.madeFrom45ZCreditableFuel && x.unrelatedOrConsolidatedQualifyingResale && x.ultimateUse != .other &&
  x.annualLifecycleRateThousandths ≤ 50000 && !barred .nuclearOrFuel x.taxpayer &&
  (!isSustainable x.aviation || x.aviation.independentCertificationSupplyChainAndData)

def Qualified (x : Facts) :=
  ¬Barred .nuclearOrFuel x.taxpayer ∧ x.registeredAtProduction ∧
  x.producedInUSAtTransportationFacility ∧ ¬x.duplicateHydrogenOr45QFacility ∧
  x.suitableVehicleOrAircraftFuel ∧ x.annualLifecycleRateThousandths ≤ 50000 ∧
  ¬x.disqualifyingCoprocessing ∧ ¬x.madeFrom45ZCreditableFuel ∧
  (isSustainable x.aviation → x.aviation.independentCertificationSupplyChainAndData) ∧
  x.unrelatedOrConsolidatedQualifyingResale ∧ x.ultimateUse ≠ .other

def sample : Facts := ⟨fiscal,⟨2025,9,12⟩,⟨2025,10,1⟩,true,false,true,true,false,false,true,
    .burnBusiness,⟨true,.d7566,false,true⟩,true,-5000,1000⟩

def valid (x : Facts) : Bool :=
  validYear x.taxpayer && salesYear x.production && salesYear x.sale && inYear x.taxpayer x.sale &&
    x.production.stamp ≤ x.sale.stamp && (!x.madeFrom45ZCreditableFuel || x.production.stamp ≥ 20250704)

def missing := "2025 production and sale, or determine section 70521(e) transition for pre-July 4 fuel made from creditable fuel"

def result (x : Facts) : Nat :=
  (x.allocableGallons * roundedFactor x.annualLifecycleRateThousandths *
    Production.fuelCents (isSustainable x.aviation) x.wageAndTrainingMet + 5) / 10

def Terms (x : Facts) (z : Nat) : Prop :=
  let v := if x.wageAndTrainingMet then (if isSustainable x.aviation then 186 else 106)
    else if isSustainable x.aviation then 37 else 21
  z = (v * x.allocableGallons * roundedFactor x.annualLifecycleRateThousandths + 5) / 10

theorem effect (x : Facts) (z : Nat) : result x = z ↔ Terms x z := by
  cases a : isSustainable x.aviation <;> cases b : x.wageAndTrainingMet <;>
    simp [result,Terms,Production.fuelCents,a,b] <;> grind

def run (x : Facts) :=
  requireFacts (valid x) missing
    (assess (qualifying x) x.wageAndTrainingMet (result x))

def Law (x : Facts) (y : Outcome Nat) :=
  Supported (valid x) missing
    (Determination (Qualified x) x.wageAndTrainingMet (Terms x) y) y

theorem agrees (x : Facts) (y : Outcome Nat) : run x = y ↔ Law x y := by
  apply supported Iff.rfl
  exact determines (by simp [qualifying,Qualified,←scope]; grind) Iff.rfl (effect x) y

def regime : Rule := rule Law run agrees sample
theorem negative_2025_aircraft :
    run sample = .special 204600 ∧
    run {sample with registeredAtProduction := false} = .outside := by decide +kernel

end Clean

end TaxLaw.CheckCorporate.FuelTransitions
