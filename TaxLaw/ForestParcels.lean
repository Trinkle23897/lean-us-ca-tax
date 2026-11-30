import TaxLaw.HabitatSales
import TaxLaw.WoodCut
import California.Excise
namespace TaxLaw.RestrictedLand
open SourceReading Procedure Merchants Lean
inductive Region where | redwood | whitewood | pineMixed
 deriving Repr,ToJson,FromJson
inductive Grade where | i | ii | iii | iv | v
 deriving Repr,ToJson,FromJson
-- BOE 2025 certified site table LTA 2024/041, dollars per acre.
def table (r : Region) (g : Grade) (inoperable : Bool) : Nat :=
 let (red,white,pine) := match (if inoperable then Grade.v else g) with
 | .i => (217,151,119)
 | .ii => (175,112,86)
 | .iii => (151,96,64)
 | .iv => (132,71,44)
 | .v => (42,36,23)
 match r with | .redwood => red | .whitewood => white | .pineMixed => pine
theorem inoperable_land (r : Region) (g : Grade) :
 table r g true = table r .v false := rfl
structure Forest where
 zoned51110Or51113NoOpenContract : Bool
 region : Region
 grade : Grade
 inoperable : Bool
 areaHundredthAcres : Nat
 assessedExistingCompatibleNonexclusiveUses : Nat
 separateStructuresAndSite : Nat
 establishedExemptTimberPrice : Nat
 deriving Repr, ToJson, FromJson
def under435 (p : Forest) :=
 p.areaHundredthAcres*table p.region p.grade p.inoperable+100*p.assessedExistingCompatibleNonexclusiveUses
theorem trees_outside_roll (p : Forest) (price : Nat) :
 under435 {p with establishedExemptTimberPrice:=price} = under435 p := rfl
structure Logging where
 parcel : Forest
 taxableHarvestDollars : Nat
 disposition : Extraction.Harvest
 eligibilityAndThreeBasesConfirmed : Bool
 deriving Repr,ToJson,FromJson
structure LoggingTax where
 dollarsPerAcre : Nat
 timberlandCents : Nat
 separateImprovementsCents : Nat
 yieldTaxCents : Nat
 businessOrdinary : Int
 businessLongTerm : Nat
 deriving Repr,DecidableEq,ToJson
def splitTimber (x : Logging) : Except String LoggingTax := do
 let p := x.parcel
 if !p.zoned51110Or51113NoOpenContract || x.disposition.transaction.way == .coalOrIron ||
    !x.eligibilityAndThreeBasesConfirmed then throw "核对林业分区、结构物另估、产出与联邦处分的税基"
 let fed ← Extraction.harvest x.disposition
 return ⟨table p.region p.grade p.inoperable,under435 p,100*p.separateStructuresAndSite,
   California.Excise.timber (100*x.taxableHarvestDollars),fed.allOrdinary,fed.classification.longTerm⟩
def trees (noAccess : Bool) : Logging :=
 ⟨⟨true,.redwood,.i,noAccess,120000,34000,80000,2000000⟩,1100000,Extraction.wood 30000 true,true⟩
example : under435 (trees false).parcel = 29440000 := rfl
def treesDefined : Article "CA:431" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (keptForHarvestForestProducts,nursery) := q
    keptForHarvestForestProducts && !nursery)⟩
def regulatoryProcedure : Article "CA:432" :=
  ⟨onFacts (fun requiredRuleCompliesAPA : Bool => requiredRuleCompliesAPA)⟩
def designation : Article "CA:433" :=
  ⟨onFacts (fun q : Bool × String =>
    let (zoned,description) := q
    !zoned || description == "Timberland Production Zone" || description == "T.P.Z.")⟩
def provisionalGrading : Article "CA:434" :=
  ⟨onFacts (fun q : Bool × Nat × Date × Date =>
    let (consulted,classes,instructions,graded) := q
    consulted && classes == 5 && instructions.stamp ≤ 19760901 && graded.stamp ≤ 19770301)⟩
def finalGrading : Article "CA:434.1" :=
  ⟨onFacts (fun q : Bool × Date × Date =>
    let (consulted,compliantRulesAdopted,grading) := q
    consulted && compliantRulesAdopted.stamp ≤ 19770301 && grading.stamp ≤ 19780301)⟩
def advisory : Article "CA:434.2" :=
  ⟨onFacts (fun q : Nat × Bool =>
    let (daysAfterEffectiveDate,appointed431) := q
    appointed431 && daysAfterEffectiveDate ≤ 30)⟩
def rates : Article "CA:434.5" :=
  ⟨onFacts (fun q : Region × Grade × Bool =>
    let (r,g,bad) := q
    table r g bad)⟩
def zoneParcel : Article "CA:435" :=
  ⟨direct (fun p : Forest => p.zoned51110Or51113NoOpenContract) under435⟩
def exemptTrees : Article "CA:436" :=
  ⟨onFacts (fun q : Nat × Bool × Bool × Bool =>
    let (fyStart,timber431,zoned,standing) := q
    (fyStart ≥ 1977 && timber431, !zoned && standing))⟩
def debtLimit : Article "CA:437" :=
  ⟨onFacts (fun q : Bool × Nat × Nat =>
    let (basedOnAssessedValue,certifiedRevenue,priorSecuredRateBP) := q
    if basedOnAssessedValue && priorSecuredRateBP>0 then some (Value.mk (certifiedRevenue*10000) priorSecuredRateBP) else none)⟩
end TaxLaw.RestrictedLand
