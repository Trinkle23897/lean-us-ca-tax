import TaxLaw.CheckCorporateSalesDates
import TaxLaw.CheckCorporateTaxYearForeignEnergy

namespace TaxLaw.CheckCorporate.PowerDates
open Lean StatutoryCheck
open California (Date)
open BusinessCreditsLaw
open ForeignEnergyLimits

structure Place where
  brownfield : Bool
  statisticalArea : Bool
  metropolitan : Bool
  fossilJobsSince2010Bps : Nat
  fossilLocalTaxSince2010Bps : Nat
  unemploymentAtLeastPreviousNational : Bool
  mineClosedHereOrAdjoining : Option Date
  coalUnitRetiredHereOrAdjoining : Option Date
  nuclearJobsSince2010Bps : Nat
  deriving Repr, ToJson, FromJson

def Place.valid (s : Place) :=
  s.mineClosedHereOrAdjoining.all Date.valid && s.coalUnitRetiredHereOrAdjoining.all Date.valid

def yearBy (cutoff : Date) : Option Date → Nat
  | some d => if d.stamp ≤ cutoff.stamp then d.year else 0
  | none => 0

def Place.location (s : Place) (cutoff : Date) : EnergyLocation :=
  ⟨s.brownfield,s.statisticalArea,s.metropolitan,s.fossilJobsSince2010Bps,s.fossilLocalTaxSince2010Bps,
   s.unemploymentAtLeastPreviousNational,yearBy cutoff s.mineClosedHereOrAdjoining,
   yearBy cutoff s.coalUnitRetiredHereOrAdjoining,false,s.nuclearJobsSince2010Bps⟩

theorem dated_coal (s : Place) (cutoff : Date) :
    retiredCoalArea (s.location cutoff) ↔
      (∃ d, s.mineClosedHereOrAdjoining = some d ∧ 2000 ≤ d.year ∧ d.stamp ≤ cutoff.stamp) ∨
      (∃ d, s.coalUnitRetiredHereOrAdjoining = some d ∧ 2010 ≤ d.year ∧ d.stamp ≤ cutoff.stamp) := by
  cases a : s.mineClosedHereOrAdjoining <;> cases b : s.coalUnitRetiredHereOrAdjoining <;>
    simp [retiredCoalArea,Place.location,yearBy,a,b] <;> grind

def county : Place := ⟨false,true,true,0,0,false,none,none,17⟩

namespace Area

structure Facts where
  taxYearStart : Date
  asOf : Date
  location : Place
  nuclearFacility : Bool
  approvalUnder45Jd2 : Bool
  authorizedConstruction : Bool
  siteSpecificPermitOrCombinedLicense : Bool
  deriving Repr, ToJson, FromJson

def advanced (x : Facts) :=
  x.nuclearFacility && (x.approvalUnder45Jd2 || (x.authorizedConstruction && x.siteSpecificPermitOrCombinedLicense))

def valid (x : Facts) : Bool :=
  salesYear x.taxYearStart && x.asOf.valid && x.taxYearStart.stamp ≤ x.asOf.stamp &&
    x.asOf.stamp < x.taxYearStart.stamp + 10000 && x.location.valid

def missing := "Facility year start, eligible test date and dated local events"

def result (x : Facts) : Bool :=
  energyArea (x.location.location x.asOf) (if advanced x then .advancedNuclear else .other) x.taxYearStart

def Terms (x : Facts) (z : Bool) : Prop :=
  let l := x.location.location x.asOf
  z ↔ (l.brownfield ∨ decliningFossilArea l ∨ retiredCoalArea l ∨ l.adjoinsQualifyingCoalTract) ∨
    (l.metropolitan ∧ l.nuclearJobsSince2010Bps ≥ 17 ∧ x.taxYearStart.stamp ≥ 20250705 ∧
     x.nuclearFacility ∧ (x.approvalUnder45Jd2 ∨ x.authorizedConstruction ∧ x.siteSpecificPermitOrCombinedLicense))

theorem effect (x : Facts) (z : Bool) : result x = z ↔ Terms x z := by
  cases z <;> simp [result,Terms,advanced,nuclearJobs,energyArea] <;> grind

def run (x : Facts) :=
  requireFacts (valid x) missing
    (assess true false (result x))

def Law (x : Facts) (y : Outcome Bool) :=
  Supported (valid x) missing
    (Determination True False (Terms x) y) y

theorem agrees (x : Facts) (y : Outcome Bool) : run x = y ↔ Law x y := by
  apply supported Iff.rfl
  exact determines (by simp) (by simp) (effect x) y

def regime : Rule := rule Law run agrees ⟨⟨2025,7,5⟩,⟨2025,9,1⟩,county,true,false,true,true⟩


end Area


namespace Electricity

structure Facts where
  taxpayer : Year
  construction : Date
  service : Date
  technology : CleanTechnology
  domestic : DomesticProducts
  location : Place
  atConstruction : Option Place
  maximumWatts : Nat
  pwa : Bool
  qualifyingServiceBasisDollars : Nat
  qualifyingOutputKwh : Nat
  lesseeSolarOrWind25d : Bool
  deriving Repr, ToJson, FromJson

def enhanced (x : Facts) := x.pwa || x.construction.stamp < 20230129 || x.maximumWatts < 1000000
def required (investment : Bool) (x : Facts) :=
  domesticThreshold (if investment then .cleanInvestment else .cleanOutput) x.construction
    (x.technology == .offshoreWind)
def community (investment : Bool) (x : Facts) :=
  let cutoff := if investment then x.service else x.taxpayer.ends
  let tech := if investment || !effective x.taxpayer then .other else x.technology
  energyArea (x.location.location cutoff) tech x.taxpayer.begins ||
    (x.construction.year ≥ 2023 && x.atConstruction.any (fun s =>
      energyArea (s.location x.construction) .other x.construction))
def bonusCount (i : Bool) (x : Facts) :=
  (if domesticMet x.domestic (required i x) then 1 else 0) + (if community i x then 1 else 0)

structure Result where
  manufacturedShareBps : Nat
  bonusCategories : Nat
  grossDollarsTimes10000 : Nat
  directPayPercentage : Nat
  deriving Repr, DecidableEq, ToJson

def sample : Facts :=
  ⟨fiscal,⟨2025,6,15⟩,⟨2025,10,1⟩,.solar,⟨true,true,44,100,false,false,0,false,false⟩,
   county,none,900000,false,1000000,200000,false⟩

def valid (investment : Bool) (x : Facts) : Bool :=
  validYear x.taxpayer && x.construction.valid && salesYear x.service &&
    x.construction.stamp ≤ x.service.stamp && x.service.stamp ≤ x.taxpayer.ends.stamp &&
    (!investment || inYear x.taxpayer x.service) && x.domestic.domesticManufacturedCost ≤ x.domestic.totalManufacturedCost &&
    x.maximumWatts > 0 && x.location.valid && x.atConstruction.all Place.valid

def missing := "2025 service and output or investment year, construction date, watts and certified costs"

def result (investment : Bool) (x : Facts) : Result :=
  let b := bonusCount investment x
  let higher := if enhanced x then 5 else 1
  let amount := if investment then x.qualifyingServiceBasisDollars * (6 + 2*b) * higher * 100
    else x.qualifyingOutputKwh * 6 * (10 + b) * higher
  ⟨required investment x,b,amount,
    directPayPct x.domestic (domesticMet x.domestic (required investment x)) x.maximumWatts x.construction⟩

def Terms (investment : Bool) (x : Facts) (z : Result) : Prop :=
  z.manufacturedShareBps = required investment x ∧ z.bonusCategories = bonusCount investment x ∧
  (if investment then z.grossDollarsTimes10000 = 100*x.qualifyingServiceBasisDollars*
       (if enhanced x then 30+10*z.bonusCategories else 6+2*z.bonusCategories)
   else z.grossDollarsTimes10000 = (10+z.bonusCategories)*x.qualifyingOutputKwh*(if enhanced x then 30 else 6)) ∧
  z.directPayPercentage = directPayPct x.domestic (domesticMet x.domestic z.manufacturedShareBps) x.maximumWatts x.construction

theorem effect (investment : Bool) (x : Facts) (z : Result) : result investment x = z ↔ Terms investment x z := by
  cases z
  cases investment <;> cases h : enhanced x <;> simp [result,Terms,h] <;> grind

def run (investment : Bool) (x : Facts) :=
  requireFacts (valid investment x) missing
    (assess (!barred .componentOrCleanElectricity x.taxpayer &&
      !(effective x.taxpayer && x.lesseeSolarOrWind25d) && (investment || x.technology != CleanTechnology.storage)) (enhanced x) (result investment x))

def Law (investment : Bool) (x : Facts) (y : Outcome Result) :=
  Supported (valid investment x) missing
    (Determination (¬Barred .componentOrCleanElectricity x.taxpayer ∧
      (¬x.lesseeSolarOrWind25d ∨ x.taxpayer.begins.stamp ≤ 20250704) ∧ (investment ∨ x.technology ≠ .storage))
      (x.maximumWatts < 1000000 ∨ x.construction.stamp < 20230129 ∨ x.pwa) (Terms investment x) y) y

theorem agrees (investment : Bool) (x : Facts) (y : Outcome Result) : run investment x = y ↔ Law investment x y := by
  apply supported Iff.rfl
  exact determines (by simp [←scope,effective]; grind) (by simp [enhanced]; grind) (effect investment x) y

def regime (investment : Bool) : Rule := rule (Law investment) (run investment) (agrees investment) sample
theorem dual_thresholds :
    (result true sample).grossDollarsTimes10000 = 4000000000 ∧
    (result false sample).grossDollarsTimes10000 = 60000000 ∧
    (result true {sample with construction := ⟨2025,6,16⟩}).grossDollarsTimes10000 = 3000000000 := by
  decide +kernel

theorem later_closure :
    let site := {county with mineClosedHereOrAdjoining := some ⟨2025,10,2⟩}
    community false {sample with location := site} = true ∧
    community true {sample with location := site} = false ∧
    community true {sample with location := site, atConstruction := some {county with brownfield := true}} = true := by
  decide +kernel

theorem nuclear_employment_output_only :
    community false {sample with technology := .advancedNuclear} = true ∧
    community true {sample with technology := .advancedNuclear} = false := by
  decide +kernel

theorem survives_sunset (tech : CleanTechnology) (start finish : Date) (old : start.stamp ≤ 20260704) :
    earlyTermination tech start finish = false := by
  have : ¬start.stamp > 20260704 := by omega
  simp [earlyTermination,this]

end Electricity


namespace Legacy

inductive Class where
  | solarOrThermal48a3AiOrIii | otherNamedSixPercent | residual
  deriving Repr, DecidableEq, ToJson, FromJson
structure Facts where
  start : Date
  service : Date
  category : Class
  qualifiedBasisNetOfRehabilitation : Nat
  fivefoldApplicable : Bool
  otherwiseAvailableBonusPoints : Nat
  deriving Repr, ToJson, FromJson
def listed (x : Facts) :=
  x.category == .otherNamedSixPercent ||
    (x.category == .solarOrThermal48a3AiOrIii && x.start.stamp < 20250101)

def valid (x : Facts) : Bool :=
  salesYear x.service && x.start.valid && x.start.stamp ≤ x.service.stamp

def missing := "2025 service date and start of construction"

def result (x : Facts) : Nat :=
  if !listed x && x.start.stamp ≥ 20250616 then 0
  else ((if listed x then 6 else 2) * (if x.fivefoldApplicable then 5 else 1)
    + x.otherwiseAvailableBonusPoints) * x.qualifiedBasisNetOfRehabilitation

def Terms (x : Facts) (z : Nat) : Prop :=
  let basis := x.qualifiedBasisNetOfRehabilitation
  let extra := basis*x.otherwiseAvailableBonusPoints
  if listed x then z = basis*(if x.fivefoldApplicable then 30 else 6)+extra
  else if x.start.stamp < 20250616 then z = basis*(if x.fivefoldApplicable then 10 else 2)+extra
  else z = 0

theorem effect (x : Facts) (z : Nat) : result x = z ↔ Terms x z := by
  cases a : listed x <;> cases b : x.fivefoldApplicable <;> simp [result,Terms,a,b] <;> grind

def run (x : Facts) :=
  requireFacts (valid x) missing
    (assess true false (result x))

def Law (x : Facts) (y : Outcome Nat) :=
  Supported (valid x) missing
    (Determination True False (Terms x) y) y

theorem agrees (x : Facts) (y : Outcome Nat) : run x = y ↔ Law x y := by
  apply supported Iff.rfl
  exact determines (by simp) (by simp) (effect x) y

def regime : Rule := rule Law run agrees ⟨⟨2025,6,16⟩,⟨2025,10,10⟩,.solarOrThermal48a3AiOrIii,100000,true,20⟩


end Legacy


namespace Component

inductive Product where
  | metallurgicalCoal | module
  deriving Repr, DecidableEq, ToJson, FromJson
structure Facts where
  taxpayer : Year
  produced : Date
  sale : Date
  product : Product
  businessProductionInUSOrPossession : Bool
  unrelatedSaleOrQualifyingIntegratedResale : Bool
  overlap48C : Bool
  costsOrDCWatts : Nat
  directMaterialsAfterPermittedExclusions : Nat
  foreignMaterials : Nat
  deriving Repr, ToJson, FromJson

def ratioPass (x : Facts) := !effective x.taxpayer || x.sale.year == 2025 ||
  x.product == .metallurgicalCoal ||
  2*(x.directMaterialsAfterPermittedExclusions-x.foreignMaterials) ≥ x.directMaterialsAfterPermittedExclusions
def categoryOpen (x : Facts) :=
  x.product != Product.metallurgicalCoal || effective x.taxpayer

def valid (x : Facts) : Bool :=
  validYear x.taxpayer && inYear x.taxpayer x.sale && x.produced.valid &&
    x.produced.year ≥ 2023 && x.produced.stamp ≤ x.sale.stamp &&
    x.foreignMaterials ≤ x.directMaterialsAfterPermittedExclusions &&
    (!effective x.taxpayer || x.sale.year == 2025 || x.product == .metallurgicalCoal ||
     0 < x.directMaterialsAfterPermittedExclusions)

def missing := "2025-start taxable year and sale, qualifying production and direct costs under the applicable MACR method"

def result (x : Facts) : Nat :=
  (if x.product == .metallurgicalCoal then 25 else 70) * x.costsOrDCWatts

def Terms (x : Facts) (z : Nat) : Prop :=
  (x.product = .module ∧ z = x.costsOrDCWatts*70) ∨
    (x.product = .metallurgicalCoal ∧ z*40 = 1000*x.costsOrDCWatts)

theorem effect (x : Facts) (z : Nat) : result x = z ↔ Terms x z := by
  cases p : x.product <;> simp [result,Terms,p] <;> omega

def run (x : Facts) :=
  requireFacts (valid x) missing
    (assess (x.businessProductionInUSOrPossession && x.unrelatedSaleOrQualifyingIntegratedResale &&
      !x.overlap48C && !barred .componentOrCleanElectricity x.taxpayer && categoryOpen x && ratioPass x) false (result x))

def Law (x : Facts) (y : Outcome Nat) :=
  Supported (valid x) missing
    (Determination (x.businessProductionInUSOrPossession ∧ x.unrelatedSaleOrQualifyingIntegratedResale ∧
      ¬x.overlap48C ∧ ¬Barred .componentOrCleanElectricity x.taxpayer ∧
      (x.product = .metallurgicalCoal → effective x.taxpayer) ∧
      (x.product ≠ .metallurgicalCoal → effective x.taxpayer → x.sale.year ≠ 2025 →
       100*(x.directMaterialsAfterPermittedExclusions-x.foreignMaterials) ≥ 50*x.directMaterialsAfterPermittedExclusions)) False (Terms x) y) y

theorem agrees (x : Facts) (y : Outcome Nat) : run x = y ↔ Law x y := by
  apply supported Iff.rfl
  exact determines (by simp [←scope,categoryOpen,ratioPass]; grind) (by simp) (effect x) y

def regime : Rule := rule Law run agrees ⟨fiscal,⟨2025,8,3⟩,⟨2026,3,12⟩,.module,true,true,false,2000000,40000,20000⟩


end Component

end TaxLaw.CheckCorporate.PowerDates
