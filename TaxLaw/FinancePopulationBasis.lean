import TaxLaw.RateElections
import TaxLaw.RightToPartition
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

def exactPercent (active : Bool) (pct : Rat) : List (Norm RegionalEffect) :=
  regionalRow (active && pct < 0) "Decrease by the following percentage." ++
  [clause active False (.percent pct.num.natAbs pct.den)]
def ppmRow (active : Bool) (ppm : Rat) := exactPercent active (ppm / 10000)
def growthPercent (previous present : Nat) : Option Rat :=
  (LevyAuthority.pct previous present).map fun (p,base) => (p : Rat)/base
def estimateRow (ok : Bool) (a : Option Rat) :=
  exactPercent (ok && a.isSome) (a.getD 0) ++
  seek (ok && a.isNone) "Verify denominator, weights and coverage before assigning a population percentage."

inductive OrderingAuthority where
  | governor | atPleasure | stateAgency | waterBoard | other
  deriving DecidableEq, Repr, ToJson, FromJson
structure StateDirective where
  issuer : OrderingAuthority
  waterDivision7 : Bool
  enforcementPublicDischarger : Bool
  newWastewaterFacility : Bool
  additionAndReplacement : Option (Nat × Nat)
  simultaneousFederalAndCleanWaterBondAssistance : Bool
  deriving Repr, ToJson, FromJson
def majorTreatment (x : StateDirective) :=
  x.newWastewaterFacility || x.additionAndReplacement.any (fun (a,r) => 5*a>r)
def directiveRows (src : String) (x : StateDirective) : Plan RegionalEffect :=
  let water := x.issuer == .waterBoard
  let order := x.issuer != .other && !(water && x.waterDivision7)
  ⟨src,[regionalRow order "Executive order, plan, requirement, rule or regulation.",
    parcelTest (x.issuer == .governor), parcelTest (x.issuer == .atPleasure),
    parcelTest (order && (water || x.issuer == .stateAgency)),
    regionalRow (water && x.enforcementPublicDischarger && majorTreatment x &&
      !x.simultaneousFederalAndCleanWaterBondAssistance)
      "Legislature intends no such enforcement order absent simultaneous federal and 1970/1974 state assistance.",
    regionalRow (majorTreatment x) "Major wastewater construction."]⟩

-- Each block counts distinct residents at the indicated census date.
structure ResidentBlock where
  residents : Nat
  adult : Bool
  stateMental : Bool
  stateOrFederalCorrectional : Bool
  federalMilitary : Bool
  barracks : Bool
  fullTimeAtFourYearEnrollment : Option Nat
  deriving Repr, ToJson, FromJson
def countedBlock (college : Bool) (p : ResidentBlock) :=
  !p.stateOrFederalCorrectional &&
  (if college then p.adult && !p.barracks && p.fullTimeAtFourYearEnrollment.getD 0 < 3000
   else !p.stateMental && !p.federalMilitary)
def districtPopulation (college : Bool) (rs : List ResidentBlock) :=
  ((rs.filter (countedBlock college)).map ResidentBlock.residents).sum
def changeOfArea (college : Bool) (q : List ResidentBlock × List ResidentBlock) :=
  growthPercent (districtPopulation college q.1) (districtPopulation college q.2)
structure AnnualPopulation where
  year : Nat
  jan1OrFallbackCensus : List ResidentBlock × List ResidentBlock
  jan1Possible : Bool
  missingRequestedData : Bool
  districtNotified : Bool
  alternativeEstimatePPM : Option Int
  districtTotalLatestCensus : Nat
  correspondingAreaTotalsInside : List (Nat × Nat)
  application : Bool
  correspondingJanuaryCounts : List ResidentBlock × List ResidentBlock
  deriving Repr, ToJson, FromJson
def collegeAreaAllowed (district : Nat) (cities : List (Nat × Nat)) :=
  let whole := (cities.map Prod.fst).sum
  whole>0 && 85*whole ≤ 100*district && 100*district ≤ 115*whole &&
    cities.all (fun (total,inside) => inside≤total && 2*inside≥total)
def populationRows (src : String) (x : AnnualPopulation) : Plan RegionalEffect :=
  let ordinary := !x.missingRequestedData
  let college := src == "2228.1"
  let data := regionalRow true "Finance may request local data." ++
    regionalRow (!ordinary) "Estimate discretionary using Finance's chosen method." ++
    regionalRow (!ordinary && college) "Notify the college district first." ++
    ppmRow (!ordinary && (!college || x.districtNotified) && x.alternativeEstimatePPM.isSome)
      ((x.alternativeEstimatePPM.getD 0 : Int) : Rat)
  let result := estimateRow ordinary (changeOfArea college x.jan1OrFallbackCensus)
  let special := collegeAreaAllowed x.districtTotalLatestCensus x.correspondingAreaTotalsInside
  if college then ⟨src,[
    regionalRow ordinary (if x.jan1Possible then "Use successive January 1 counts on assessed-value boundaries."
      else "Use successive fall school census weeks on assessed-value boundaries.") ++
      result ++ dueOn ordinary ⟨x.year,5,15⟩,
    data,regionalRow special "May apply for the total-population change of the corresponding area." ++
      regionalRow (special && x.application) "Finance prepares optional substitute under 2227." ++
      estimateRow (special && x.application) (changeOfArea false x.correspondingJanuaryCounts)]⟩
  else ⟨src,[regionalRow ordinary "Finance transmits prior to current January 1 change to city or county." ++
      result ++ dueOn (ordinary && x.year != 2021) ⟨x.year,5,1⟩,
    dueOn (ordinary && x.year == 2021) ⟨2021,5,7⟩, data]⟩
inductive DistrictExtent where
  | withinCity | unincorporatedOnly | oneCounty | counties
  deriving DecidableEq, Repr, ToJson, FromJson
structure DistrictChange where
  place : DistrictExtent
  cityOrUnincorporatedPPM : Int
  countyPPM : Int
  electCounty : Bool
  disjointAreas : Bool
  weightsAndPpm : List (Nat × Int)
  year : Nat
  governingBodyFindsInaccurate : Bool
  requested : Option Date
  specialPPM : Option Int
  actualPreparationCost : Nat
  deriving Repr, ToJson, FromJson
def districtWeighted (x : DistrictChange) : Option Rat :=
  let weight := (x.weightsAndPpm.map Prod.fst).sum
  let numerator := (x.weightsAndPpm.map (fun (w,r) => (w : Int)*r)).sum
  if weight == 0 || !x.disjointAreas then none else some ((numerator : Rat)/(10000*weight))
def districtEstimateRows (src : String) (x : DistrictChange) : Plan RegionalEffect :=
  let special := x.governingBodyFindsInaccurate &&
    x.requested.any (fun d => d.year == x.year && d.month < 6)
  let use := fun kind => !special && x.place == kind
  ⟨src,[regionalRow (!special) "Use section 2227 figures.",
    ppmRow (use .withinCity) x.cityOrUnincorporatedPPM,
    ppmRow (use .unincorporatedOnly) (if x.electCounty then x.countyPPM else x.cityOrUnincorporatedPPM),
    ppmRow (use .oneCounty && x.electCounty) x.countyPPM ++
      estimateRow (use .oneCounty && !x.electCounty) (districtWeighted x),
    estimateRow (use .counties) (districtWeighted x),
    regionalRow true "Finance determines weights and may request local data.",
    dueOn x.governingBodyFindsInaccurate ⟨x.year,5,31⟩ ++ dueOn special ⟨x.year,8,31⟩ ++
      regionalRow special "Use the Finance special estimate and reimburse actual preparation cost." ++
      ppmRow (special && x.specialPPM.isSome) ((x.specialPPM.getD 0 : Int) : Rat) ++
      seek (special && x.specialPPM.isNone) "Obtain the required estimate." ++ regionalAmount special x.actualPreparationCost]⟩

def enrolledBlock (n : Nat) : ResidentBlock := ⟨70,true,false,false,false,false,some n⟩
def sampleAreaCount : AnnualPopulation :=
  let population := ([enrolledBlock 2700],[enrolledBlock 3000,{enrolledBlock 2500 with residents := 90}])
  ⟨2021,population,true,false,false,none,85,[(100,50)],true,population⟩
theorem enrollment_and_area_thresholds :
    countedBlock true (enrolledBlock 3000) = false ∧ countedBlock true (enrolledBlock 2999) = true ∧
    collegeAreaAllowed 115 [(100,50)] = true ∧ collegeAreaAllowed 116 [(100,50)] = false ∧
    collegeAreaAllowed 115 [(100,49)] = false := by decide
end TaxLaw.StateProcedureLaw
