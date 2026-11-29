import TaxLaw.SeparateRoll
namespace TaxLaw.LevyAuthority
open SourceReading Procedure Merchants Lean
inductive LocalKind where
 | city | county | both | specialDistrict | school | collegeDistrict | schoolSuperintendent
 | authority | otherSubdivision | other
 deriving DecidableEq,ToJson,FromJson,Repr
def city (k : LocalKind) := k == .city
def county (k : LocalKind) := k == .county || k == .both
def school (k : LocalKind) := [LocalKind.school,.collegeDistrict,.schoolSuperintendent].contains k
theorem combined_counts_as_county : !city .both && county .both := by decide
def after (law : Date) := decide (law.stamp>19730101)
def court (order incurred : Date) (finalOrder taking recentContract priorFailure : Bool) :=
 finalOrder && (after order || (order.stamp<19720701 && incurred.stamp>19730630)) &&
 !(taking || recentContract || priorFailure)
def federal (whenImposed : Date) (compelled substantialLoss funded optional : Bool) :=
 after whenImposed && (compelled || substantialLoss) && !funded && !optional
theorem taking_not_included (a b : Date) (f x y : Bool) : court a b f true x y=false := by
 simp [court]
theorem optional_not_included (a : Date) (d p paid : Bool) : federal a d p paid true=false := by
 simp [federal]
def pct (prior now : Nat) : Option (Int × Nat) :=
 if prior=0 then none else some (100*((now:Int)-prior),prior)
def definitions : Article "CA:2201" :=
  ⟨onFacts (fun contrary : Bool => !contrary)⟩
def adValorem : Article "CA:2202" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (rateApplied,valueAssessed) := q
    rateApplied && valueAssessed)⟩
def cityOnly : Article "CA:2203" :=
  ⟨onFacts city⟩
def classified : Article "CA:2204" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (statutory,different) := q
    statutory && different)⟩
def judicial : Article "CA:2205" :=
  ⟨onFacts (fun q : Date × Date × Bool × Bool × Bool × Bool =>
    let (order,incurred,isFinal,condemnation,newPerformance,failedStateMandate) := q
    court order incurred isFinal condemnation newPerformance failedStateMandate)⟩
def federalCosts : Article "CA:2206" :=
  ⟨onFacts (fun q : Date × Bool × Bool × Bool × Bool =>
    let (date,federalDuty,stateToPreventPenalty,paid,optional) := q
    federal date federalDuty stateToPreventPenalty paid optional)⟩
def ballotCosts : Article "CA:2206.5" :=
  ⟨onFacts (fun q : Date × Bool × Bool × Bool =>
    let (date,express,statewide,financed) := q
    date.stamp>19750902 && express && statewide && !financed)⟩
def countyCity : Article "CA:2208" :=
  ⟨onFacts county⟩
def districts : Article "CA:2208.5" :=
  ⟨onFacts school⟩
def executive : Article "CA:2209" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (governor,pleasure,stateBody,waterDivisionSeven) := q
    governor || pleasure || (stateBody && !waterDivisionSeven))⟩
def legislated : Article "CA:2210" :=
  ⟨onFacts (fun q : Bool × Date =>
    let (byLegislature,enacted) := q
    byLegislature && after enacted)⟩
def agency : Article "CA:2211" :=
  ⟨onFacts (fun q : LocalKind × Bool =>
    let (kind,otherPoliticalSubdivision) := q
    city kind || county kind || kind == LocalKind.specialDistrict || kind == LocalKind.authority || kind == LocalKind.otherSubdivision || otherPoliticalSubdivision)⟩
def living : Article "CA:2212" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (priorApr,nowApr) := q
    pct priorApr nowApr)⟩
def rateDefinition : Article "CA:2213" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (perAssessedUnit,landOnly,landWithBuildings) := q
    (perAssessedUnit,perAssessedUnit && (landOnly || landWithBuildings)))⟩
def salesDefinition : Article "CA:2214" :=
  ⟨onFacts (fun q : Bool × Bool × Nat =>
    let (cityOrCounty,partOneHalf,loss) := q
    cityOrCounty && partOneHalf && loss>0)⟩
def special : Article "CA:2215" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
    let (limitedLocalFunction,excluded,taxAuthority,allocation95,formationPower) := q
    !excluded && limitedLocalFunction && (taxAuthority || allocation95 && formationPower))⟩
def deemedSpecial : Article "CA:2216" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (countyFreeLibrary,countyFireProtection,countyRoadDistrict) := q
    countyFreeLibrary || countyFireProtection || countyRoadDistrict)⟩
def population : Article "CA:2227" :=
  ⟨onFacts (fun q : Nat × Bool × Nat × Nat =>
    let (year,supplied,netJanPrior,netJanCurrent) := q
    (California.Date.mk year 5 (if year=2021 then 7 else 1), supplied, pct netJanPrior netJanCurrent))⟩
def adultPopulation : Article "CA:2228.1" :=
  ⟨onFacts (fun q : Nat × Bool × Nat × Nat =>
    let (year,supplied,eligiblePrior,eligibleCurrent) := q
    (California.Date.mk year 5 15,supplied,pct eligiblePrior eligibleCurrent))⟩
def alternativePopulation : Article "CA:2228" :=
  ⟨onFacts (fun q : Bool × Date × Nat =>
    let (foundInaccurate,applied,actualCost) := q
    if foundInaccurate && applied.month<6 then some (California.Date.mk applied.year 9 1,actualCost) else none)⟩
end TaxLaw.LevyAuthority
