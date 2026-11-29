import TaxLaw.EquipmentRecovery
namespace TaxLaw.Utilities
open SourceReading Procedure Merchants Lean
def timber (forestProducts nursery : Bool) := forestProducts && !nursery
structure Ownership where
 immediatelyBefore : Bool
 firstTitleAfterFederalOrExemptCut : Bool
 legalBeneficialOrOwnerDownedHere : Bool
 ownLandScaledContract : Bool
 passageOfTitleClause : Bool
 deriving Repr,ToJson,FromJson
def owns (o : Ownership) :=
 o.immediatelyBefore || o.firstTitleAfterFederalOrExemptCut || o.legalBeneficialOrOwnerDownedHere ||
 (o.ownLandScaledContract && !o.passageOfTitleClause)
structure Quarter where
 scaleDate : Date
 owner : Ownership
 caTimber : Bool
 harvestedOrCausedHarvest : Bool
 acquiredFromExemptOwner : Bool
 unauthorizedHarvestOfAnother : Bool
 netVolumeMilliAndSchedulePriceCents : List (Nat × Nat)
 singleOperationQuarterEntireAndValuesVerified : Bool
 deriving Repr,ToJson,FromJson
def responsible (p : Quarter) :=
 p.caTimber && ((owns p.owner && (p.harvestedOrCausedHarvest || p.acquiredFromExemptOwner)) ||
 p.unauthorizedHarvestOfAnother)
def value (p : Quarter) := (p.netVolumeMilliAndSchedulePriceCents.map (fun n => n.1*n.2)).sum
def low (v : Nat) := decide (v≤300000000)
def timberTax (millicents : Nat) := if low millicents then 0 else 29*millicents
theorem entire_operation (n : Nat) (h : n>300000000) : timberTax n=29*n := by
 simp [timberTax,low,Nat.not_le.mpr h]
theorem no_splitting (a b : Nat) :
 timberTax a + timberTax b ≤ timberTax (a+b) := by simp [timberTax,low]; grind
structure Yield where
 liablePerson : Bool
 exemptLow : Bool
 immediateHarvestMilliCents : Nat
 millionthsCent : Nat
 deriving Repr,DecidableEq,ToJson
def yieldReport (p : Quarter) : Except String Yield := do
 if !p.scaleDate.valid2025 || !p.singleOperationQuarterEntireAndValuesVerified then
   throw "Verify the harvest operation, quarter, scaling dates, schedule and all net volumes and adjustments."
 let v := value p
 return ⟨responsible p,responsible p && low v,v,if responsible p then timberTax v else 0⟩
def harvest (next : Nat) : Quarter :=
 ⟨⟨2025,7,31⟩,⟨true,false,false,false,false⟩,true,true,false,false,
  [(20000,10000),(10000,10000),(next,10000)],true⟩
def adjustment (county : String) :=
 ["Alpine","Del Norte","El Dorado","Glenn","Humboldt","Lassen","Mendocino","Modoc","Nevada",
  "Placer","Plumas","Shasta","Sierra","Siskiyou","Tehama","Trinity","Yuba"].contains county
def adjustedPerThousand (priorRate priorGeneral priorAssessed currentGeneral currentAssessed : Nat) :=
 let top := priorRate * currentGeneral * priorAssessed
 let bottom := priorGeneral * currentAssessed
 if bottom==0 || priorAssessed==0 then none else some ((2*top+bottom)/(2*bottom))
def name_38101 : Article "CA:38101" :=
  ⟨CivicProperty.institution "Timber Yield Tax Law."⟩
def policy_38101_5 : Article "CA:38101.5" :=
  ⟨CivicProperty.institution "Manage forest resources responsibly. No intent to take private property without required compensation."⟩
def meaning_38102 : Article "CA:38102" :=
  ⟨onFacts (fun contextRequiresOtherwise : Bool => !contextRequiresOtherwise)⟩
def trees_38103 : Article "CA:38103" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (forestProducts,nurseryStock) := q
    timber forestProducts nurseryStock)⟩
def area_38103_1 : Article "CA:38103.1" :=
  ⟨onFacts (fun q : Bool × Nat =>
    let (timberUseIncludingCompatible,annualAverageCubicFeetPerAcreThousandths) := q
    timberUseIncludingCompatible && annualAverageCubicFeetPerAcreThousandths≥15000)⟩
def owner_38104 : Article "CA:38104" :=
  ⟨onFacts owns⟩
def rateCounties_38105 : Article "CA:38105" :=
  ⟨onFacts adjustment⟩
def persons_38106 : Article "CA:38106" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (individual,groupActsAsUnit,publicBody,otherListed) := q
    individual || groupActsAsUnit || publicBody || otherListed)⟩
def scale_38108 : Article "CA:38108" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
    let (nationalForest,approvedAlternative,definiteBillBasis,beforeOrOnFirstDelivery,quantityDefiniteBySpecies) := q
    approvedAlternative || (if nationalForest then definiteBillBasis else quantityDefiniteBySpecies && beforeOrOnFirstDelivery))⟩
def value_38109 : Article "CA:38109" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Bool =>
    let (christmasTree,bulkSaleNearestArea,count,ordinaryImmediateOnStump) := q
    if christmasTree then bulkSaleNearestArea && count≥100 else ordinaryImmediateOnStump)⟩
def yield_38110 : Article "CA:38110" :=
  ⟨onFacts yieldReport⟩
def yield_38115 : Article "CA:38115" :=
  ⟨yield_38110.rule⟩
def yield_38116 : Article "CA:38116" :=
  ⟨yield_38110.rule⟩
def adjust_38202 : Article "CA:38202" :=
  ⟨onFacts (fun q : Nat × Nat × Nat × Nat × Nat =>
    let (priorRate,priorGeneral,priorAssessed,nowGeneral,nowAssessed) := q
    adjustedPerThousand priorRate priorGeneral priorAssessed nowGeneral nowAssessed)⟩
def certify_38203 : Article "CA:38203" :=
  ⟨onFacts (fun d : Date => (California.Date.mk (d.year-1) 12 31,California.Date.mk d.year 1 1))⟩
def schedule_38204 : Article "CA:38204" :=
  ⟨onFacts (fun q : Date × Bool × Bool =>
    let (d,materialChange,ownAfterConsultationOrOwnerApplication) := q
    (if d.month≥7 then California.Date.mk d.year 6 30 else California.Date.mk (d.year-1) 12 31,materialChange && ownAfterConsultationOrOwnerApplication))⟩
def register_38351 : Article "CA:38351" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (ownerHarvestPlan,mustNotifyForester,christmasTreeOwner,firstTitleExempt) := q
    ownerHarvestPlan || mustNotifyForester || christmasTreeOwner || firstTitleExempt)⟩
end TaxLaw.Utilities
