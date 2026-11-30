import TaxLaw.SpecialFirstYear
import TaxLaw.ChangedProductionUse

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open California (Date)

inductive Material168 where
  | ineligible | plastic | glass | textile | rubber | packaging | fiber | metals | usedDisplay | cpu
  deriving Repr, BEq, ToJson, FromJson

inductive Process168 where
  | other | manufacturing | agricultural | chemical | refining
  deriving Repr, BEq, ToJson, FromJson

structure Production168 where
  solelyDomesticSecondGenerationFuel : Bool := false
  ceasedQualifiedFuelUse : Bool := false
  fuelRecapture : Nat := 0
  refineryElection : Bool := false
  exemptFinancedAnywhere : Bool := false
  optOutL : Bool := false
  material : Material168 := .ineligible
  exclusivelyCollectDistributeOrProcess : Bool := false
  substitutesVirginMaterial : Bool := false
  equipmentOrNecessarySoftware : Bool := false
  haulingEquipment : Bool := false
  usefulMonths : Nat := 0
  bindingDate : Option Date := none
  builtForOwnUse : Bool := false
  optOutM : Bool := false
  inUSOrPossessions : Bool := false
  process : Process168 := .other
  significantTransformation : Bool := false
  tangiblePersonalProduct : Bool := false
  sameBuildingRetailFoodDrink : Bool := false
  ownUseIncludingDeemed : Bool := false
  priorProductionJan21May25 : Bool := false
  constructionStart : Date := ⟨2025,1,1⟩
  designatedBasis : Option Nat := none
  integralWithoutOfficeAndUnrelatedBasis : Nat := 0
  timelyElectionN : Bool := false
  disaster2030 : Bool := false
  extension : Option Date := none
  laterUse : Option ExpenseLaw.Change168 := none
  deriving Repr, ToJson, FromJson

namespace Production168
def contractAfter (q : Production168) (stamp : Nat) := q.bindingDate.all (fun d => d.valid && d.stamp>stamp)

def eligibleFuel (q : Production168) (r : RecoveryElection) (b : FirstYear168) (f : Bool) :=
  q.solelyDomesticSecondGenerationFuel && !q.optOutL && !q.refineryElection &&
  !q.exemptFinancedAnywhere && !r.required f && r.tangibleAllowable167 &&
  (r.asset.original || b.deemedFirst) && r.asset.placed.stamp≥b.acquiredForTax.stamp &&
  r.asset.placed.valid && r.asset.placed.year≤2020 &&
  b.purchase179 && b.acquiredForTax.valid && b.acquiredForTax.stamp>20061220 &&
  q.contractAfter 20061220 && b.specialRate r f==0

def materials (q : Production168) :=
  q.material != .ineligible && q.exclusivelyCollectDistributeOrProcess &&
    q.equipmentOrNecessarySoftware && !q.haulingEquipment

def ownBuilt (q : Production168) :=
  q.builtForOwnUse && q.constructionStart.valid && q.constructionStart.stamp≥20080901

def eligibleReuse (q : Production168) (r : RecoveryElection) (b : FirstYear168) (f : Bool) :=
  q.materials && r.applies && q.usefulMonths≥60 && r.asset.original && r.asset.placed.stamp≥20080901 &&
  (q.ownBuilt || ((b.purchase179 && b.acquiredForTax.valid && b.acquiredForTax.stamp≥20080901 ||
       q.bindingDate.isSome) && q.contractAfter 20080831)) &&
  !q.optOutM && !r.required f && b.specialRate r f==0

def productOK (q : Production168) := q.tangiblePersonalProduct && !q.sameBuildingRetailFoodDrink
def transformation (q : Production168) :=
  q.process != .other && q.productOK && q.significantTransformation

def toPlant (q : Production168) (r : RecoveryElection) (b : FirstYear168) (f : Bool)
    (basis : Nat) : ExpenseLaw.FactoryElection :=
  { totalBasis:=basis,designated:=q.designatedBasis,subjectTo168:=r.applies && r.asset.gds==468,
    disasterAreaDuring2030AndDeclared:=q.disaster2030,secretaryExtendedCutoff:=q.extension,
    asset:={integralPortionOfUSNonresidentialFactory := q.integralWithoutOfficeAndUnrelatedBasis
            producesQualifiedProductBySubstantialTransformation := q.inUSOrPossessions && q.transformation
            useIsTaxpayers := q.ownUseIncludingDeemed
            requiredADS := r.alternative f
            constructionBegan := q.constructionStart
            originalUser := r.asset.original
            purchased := b.acquiredForTax
            armsLength179Purchase := b.purchase179 && q.bindingDate.all Machine.inWindow
            usedInRestrictedPeriodByAnyoneOrPreviouslyByBuyer :=
              q.priorProductionJan21May25 || b.previouslyUsedByBuyer
            serviceDate := r.asset.placed
            designatedOnValidElection := q.timelyElectionN}}

def factoryAmount (q : Production168) (r : RecoveryElection) (b : FirstYear168) (f : Bool)
    (cost : Nat) := ((ExpenseLaw.allowance168n (q.toPlant r b f cost)).map (·.regular)).getD 0

def additional (q : Production168) (r : RecoveryElection) (b : FirstYear168) (f : Bool) (cost : Nat) :=
  let factory := min cost (q.factoryAmount r b f cost)
  let rest := cost-factory
  let next := if q.eligibleReuse r b f || q.eligibleFuel r b f then (rest+1)/2
              else b.allowance r f rest
  factory+min rest next

def lines (q : Production168) (r : RecoveryElection) (b : FirstYear168) (f : Bool)
    (cost : Nat) : List EstimateLine :=
  let d := r.asset.placed
  let plant := q.toPlant r b f cost
  let qpp := q.factoryAmount r b f cost
  let n := qpp>0
  let amount := baseLine n qpp
  let half := (cost-qpp+1)/2
  let fuel := q.eligibleFuel r b f
  let reuse := q.eligibleReuse r b f
  let k := b.specialRate r f>0
  let t := metTest
  let purchase := b.purchase179 && b.acquiredForTax.stamp≥20080901 && q.contractAfter 20080831
  let contract := q.bindingDate.isSome && q.contractAfter 20080831
  let change := q.laterUse.bind fun x =>
    (ExpenseLaw.changeUse {x with placed:=d,designatedBasis:=qpp}).getD none
  let lost := n && change.isSome
  let recaptured := change.getD ⟨0,0,0,0⟩
  let cd := q.bindingDate.getD b.acquiredForTax
  [t fuel,baseLine fuel half,baseLine fuel (cost-qpp-half),t fuel,t q.solelyDomesticSecondGenerationFuel,
   t (r.asset.original && d.stamp>20061220),t (b.purchase179 && b.acquiredForTax.stamp>20061220 &&
     q.contractAfter 20061220),t (d.year<2021),t k,t (r.required f),t (q.exemptFinancedAnywhere || f),
   taxLine q.optOutL "Exclude entire class.",t (b.acquisition r.asset),baseLine fuel half,
   baseLine (q.solelyDomesticSecondGenerationFuel && q.ceasedQualifiedFuelUse) q.fuelRecapture,t q.refineryElection,
   t reuse,baseLine reuse half,baseLine reuse (cost-qpp-half),t reuse,t reuse,t r.applies,
   t (q.usefulMonths≥60),t (r.asset.original && d.stamp≥20080901),t (purchase || contract || q.ownBuilt),
   t purchase,t contract,t k,t (r.required f),taxLine q.optOutM "Exclude entire class.",
   t q.ownBuilt,baseLine reuse half,t q.materials,t q.materials,t q.haulingEquipment,
   t (q.material != .ineligible),t (q.material== .usedDisplay || q.material== .cpu),
   t (q.material== .usedDisplay),t (q.material== .cpu),t q.substitutesVirginMaterial,
   t n,amount,baseLine n (cost-qpp),t n,t n,t plant.subjectTo168,t (q.transformation && q.ownUseIncludingDeemed),
   t q.inUSOrPossessions,t r.asset.original,t (Machine.inWindow q.constructionStart),
   baseLine q.timelyElectionN plant.portion,t (d.stamp<plant.cutoff),t (!q.ownUseIncludingDeemed),
   t (Machine.inWindow b.acquiredForTax && plant.asset.armsLength179Purchase &&
     !plant.asset.usedInRestrictedPeriodByAnyoneOrPreviouslyByBuyer),
   t (!q.priorProductionJan21May25),t (!b.previouslyUsedByBuyer),t b.purchase179,t q.bindingDate.isSome,
   numbers q.bindingDate.isSome (min b.acquiredForTax.stamp cd.stamp),
   numbers q.bindingDate.isSome (max b.acquiredForTax.stamp cd.stamp),
   baseLine q.timelyElectionN (cost-q.integralWithoutOfficeAndUnrelatedBasis),t q.transformation,
   t (q.process== .agricultural || q.process== .chemical),t q.productOK,t b.deemedFirst,
   numbers (q.disaster2030 || q.extension.isSome) plant.cutoff,amount,amount,amount,
   taxLine n "Separate class deemed elected out of (k), (l) and (m).",t (r.alternative f),
   t lost,baseLine lost recaptured.ordinaryGain,numbers lost recaptured.deemedDisposed,
   baseLine lost recaptured.ordinaryGain,baseLine lost recaptured.adjustedBasis ++
     numbers lost recaptured.depreciationRestart,t q.timelyElectionN,baseLine q.timelyElectionN plant.portion,
   numbers q.timelyElectionN d.year,taxLine q.timelyElectionN "Observe return election guidance.",
   taxLine q.timelyElectionN "Revocation only with extraordinary consent.",
   taxLine n "Use implementing guidance.",t q.transformation,rateAtRow lost (q.laterUse.map (·.shareBP) |>.getD 0) 10000]
end Production168

theorem additional_limited_by_basis (q : Production168) (r : RecoveryElection) (b : FirstYear168)
    (f : Bool) (n : Nat) : q.additional r b f n ≤ n := by
  unfold Production168.additional
  dsimp only
  omega

end TaxLaw.IncomeDeductionsLaw
