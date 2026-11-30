import TaxLaw.SiteSystems
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.RealEstateLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)
open Build (Activity Project Site Installation)
deriving instance Repr, ToJson, FromJson for Activity, Build.Filing

inductive ImprovementEvent where
  | onePart (sinceLastLien : Bool) (work : Activity) (dollars : Nat)
  | sameSite (x : Site)
  | transmit (x : Build.Filing) (issueOrFinalize : Date)
  | installed2025 (x : Installation)
  | futureSolar (qualifiedBefore2027 ownershipLaterChanged : Bool)
  | retrofit (x : Project) (fullProject speciallyAdaptedOrQualifyingPart : Nat)
  deriving Repr, ToJson, FromJson

inductive ProjectResult where
  | outside
  | affectedPartCents (amount : Nat)
  | reviewedReconstruction (estimate : Build.Finding)
  | transmitRecords (description : String) (last : Option Date)
  | protectedValue (excludedCents outsideExclusionCents : Nat)
  | priorSolarExclusionSurvives (continues : Bool)
  deriving Repr, ToJson, DecidableEq

def qualifyingProject (gross protectedCents : Nat) : ProjectResult :=
   .protectedValue protectedCents (gross-protectedCents)

def siteImprovement : String → ImprovementEvent → Option (Resolution ProjectResult)
 | "70", .onePart since work price =>
    some ⟨since,!Build.newPart work,.outside,.affectedPartCents (100*price),.affectedPartCents 0⟩
 | "70.5", .sameSite x => do
    let v ← (Build.rebuildSite x).toOption
    return .onlyWhen (x.disaster.stamp≥20170101) .outside (.reviewedReconstruction v)
 | "72", .transmit form issued => do
    guard issued.valid
    let last := match form with
       | .occupancyOrCompletion => some (California.Statute.plusDays 30 issued)
       | _ => none
    return .onlyWhen true .outside (.transmitRecords (Build.transmission form) last)
 | k, .installed2025 x => do
    guard (if Build.solarType x.kind then k=="73" else k=="74.8")
    let worth := 100*x.assessedFullValue
    let allowed := Build.excluded2025 x
    return ⟨true,x.subsequentOwnershipChange,.outside,qualifyingProject worth allowed,qualifyingProject worth 0⟩
 | "73", .futureSolar earlier changed =>
    some ⟨earlier,changed,.priorSolarExclusionSurvives false,
                           .priorSolarExclusionSurvives true,.priorSolarExclusionSurvives false⟩
 | k, .retrofit x whole amount => do
    guard (x.complete.valid2025 && amount≤whole)
    return ⟨k==Build.route x.improvement,Build.protectedPart x,.outside,
            qualifyingProject (whole*100) 0,qualifyingProject (whole*100) (amount*100)⟩
 | _,_ => none

theorem limited_to_component (total excluded : Nat) (upper : excluded ≤ total) :
   ∃ taxable, qualifyingProject total excluded = .protectedValue excluded taxable ∧
      excluded+taxable=total := by exact ⟨total-excluded,rfl,by omega⟩

def dualPower (resale : Bool) : ImprovementEvent :=
  .installed2025 ⟨.solar true false true .shared,16000,resale,none⟩
def rainInitial (builderUsed : Bool) : ImprovementEvent :=
  .installed2025 ⟨.rain true true,8000,false,some ⟨true,true,builderUsed,true,1000⟩⟩
def moreAccessible (home : Bool) : ImprovementEvent :=
  let install : Build.Access := ⟨true,home,true,true,true,true,⟨29,true,true⟩⟩
  .retrofit ⟨⟨2025,4,23⟩,true,.accessibility install⟩ 18000 14000
def shake (day : Nat) : ImprovementEvent :=
  .retrofit ⟨⟨2025,7,6⟩,true,.seismic true false false true ⟨day,true,true⟩⟩ 12000 11000

theorem whole_new_addition :
  resolve (siteImprovement "74.3") (moreAccessible true) = some (.protectedValue 1400000 400000) ∧
  resolve (siteImprovement "74.6") (moreAccessible true) = some .outside ∧
  resolve (siteImprovement "74.6") (moreAccessible false) = some (.protectedValue 0 1800000) :=
  by decide +kernel

theorem avoid_solar_and_rain_double_claim :
  resolve (siteImprovement "73") (dualPower false) = some (.protectedValue 1200000 400000) ∧
  resolve (siteImprovement "73") (dualPower true) = some (.protectedValue 0 1600000) ∧
  resolve (siteImprovement "74.8") (rainInitial false) = some (.protectedValue 700000 100000) ∧
  resolve (siteImprovement "74.8") (rainInitial true) = some (.protectedValue 0 800000) :=
  by decide +kernel

theorem assessment_of_work (k : String) (x : ImprovementEvent) (v : ProjectResult) :
    resolve (siteImprovement k) x=some v ↔ permits (siteImprovement k) x v :=
  prescribed_effect (siteImprovement k) x v
end TaxLaw.RealEstateLaw
