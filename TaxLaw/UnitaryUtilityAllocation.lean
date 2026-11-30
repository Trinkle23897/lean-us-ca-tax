import TaxLaw.MarketEntries
import TaxLaw.MultiCounty
import TaxLaw.ElectionContinuityForS

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
namespace UtilityAllocationJson
deriving instance Repr, ToJson, FromJson for Allot.Unitary
end UtilityAllocationJson

/-- Revenue allocations retain the exact ratio until county rounding. -/
abbrev CountyRatio := Nat × Nat

def countyFraction (n d : Nat) : CountyRatio :=
  let g := Nat.gcd n d
  (n/g,d/g)

def addCountyShares (a b : CountyRatio) : CountyRatio :=
  countyFraction (a.1*b.2+b.1*a.2) (a.2*b.2)

def scaleCountyShare (n : Nat) (q : CountyRatio) := countyFraction (n*q.1) q.2

structure CountyRateData where
  localRollRestoringHomeExemptions : Nat := 0
  utilityRoll : Nat := 0
  securedAllLevy : Nat := 0
  securedDebt : Nat := 0
  unitaryRoll : Nat := 0
  unitaryDebt : Nat := 0
  securedDebtPrecedingExcludingUnitary : Nat := 0
  subjectValue : Nat := 0
  deriving Repr, ToJson, FromJson


structure UnitaryRates where
  first : CountyRatio
  forDebt : CountyRatio
  total : CountyRatio
  calculatedTax : CountyRatio
  deriving Repr, DecidableEq, ToJson

def countyUnitaryRates (year : Nat) (d : CountyRateData) : Option UnitaryRates := do
  let secured := d.localRollRestoringHomeExemptions+d.utilityRoll
  guard (year ≥ 1988 && secured > 0 && d.unitaryRoll > 0 && d.securedDebt ≤ d.securedAllLevy &&
    d.unitaryDebt ≤ d.securedDebt && (year == 1988 || d.securedDebtPrecedingExcludingUnitary > 0 || d.unitaryDebt == 0))
  let first := countyFraction (d.securedAllLevy-d.securedDebt) secured
  let factor := if year == 1988 || d.unitaryDebt == 0 then (1,1)
    else (d.securedDebt-d.unitaryDebt,d.securedDebtPrecedingExcludingUnitary)
  let debt := countyFraction (d.unitaryDebt*factor.1) (d.unitaryRoll*factor.2)
  let total := addCountyShares first debt
  return ⟨first,debt,total,scaleCountyShare d.subjectValue total⟩

structure DebtLevyData where
  required93 : Nat := 0
  priorUnitary : Nat := 0
  prior100c : Nat := 0
  priorTotal : Nat := 0
  firstDebtYear : Bool := false
  deriving Repr, ToJson, FromJson

def jurisdictionDebtWeight (d : DebtLevyData) : Option CountyRatio := do
  let use := if d.firstDebtYear then d.prior100c else d.priorUnitary
  guard (d.priorTotal > 0 && use ≤ d.priorTotal)
  return countyFraction (use*d.required93) d.priorTotal

def apportionedDebt (sum : CountyRatio) (list : List DebtLevyData) (i : Nat) : Option CountyRatio := do
  let weights ← list.mapM jurisdictionDebtWeight
  let portion ← weights[i]?
  let whole := weights.foldl addCountyShares (0,1)
  guard (whole.1 > 0 && sum.2 > 0)
  return countyFraction (sum.1*portion.1*whole.2) (sum.2*portion.2*whole.1)

structure UtilityDevelopment where
  july1987Plan : Bool := false
  july1990Plan : Bool := false
  newConstructionPlan : Bool := false
  transmittalAndDescription : Bool := false
  subsidiaryBefore2007ServiceSince2007 : Bool := false
  jointRedevelopmentPlan : Bool := false
  countiesServed : Nat := 0
  situsAnnualCounterfactual : Nat := 0
  transmitted : California.Date := ⟨2025,1,1⟩
  deriving Repr, ToJson, FromJson

structure UtilityPriority where
  school : Nat := 0
  county : Nat := 0
  nonenterpriseDistrict : Nat := 0
  allRevenue : Nat := 0
  deriving Repr, ToJson, FromJson

def priorValid (q : UtilityPriority) :=
  q.school+q.county+q.nonenterpriseDistrict ≤ q.allRevenue && q.allRevenue > 0

structure UtilitySplit where
  allocation : Allot.Share
  divisor : Nat
  schools : Option CountyRatio
  countyShare : Option CountyRatio
  districtShare : Option CountyRatio
  deriving Repr, DecidableEq, ToJson

/-- Use integer shares in a common denominator so divisions by 10/50
    and the number of water districts lose no fractional amounts. -/
def powerProceeds (x : Allot.PowerTax) (previous : Option UtilityPriority) : Option UtilitySplit := do
  let shares := previous.filter fun _ => Allot.generalPlant x.unit
  guard (shares.all priorValid)
  let div := 100*max 1 x.waterDistrictCount*(shares.map (·.allRevenue)).getD 1
  let gross := x.firstRateRevenues * div
  let amount (f : UtilityPriority → Nat) := shares.map fun p => countyFraction (x.firstRateRevenues*f p) p.allRevenue
  let priority := (shares.map fun p => (gross/p.allRevenue)*(p.school+p.county+p.nonenterpriseDistrict)).getD
      (x.relevantCountySchoolAndDistrictPriority*div)
  let p ← (Allot.electric {x with firstRateRevenues := gross, relevantCountySchoolAndDistrictPriority := priority}).toOption
  let found ← p
  return ⟨found,div,amount (·.school),amount (·.county),amount (·.nonenterpriseDistrict)⟩

structure JobObligation where
  calculatedYear : Nat := 0
  currentJobs : Nat := 0
  precedingJobs : Nat := 0
  verifiedOnFormerDuPontTract : Bool := false
  firstPlan : Bool := false
  extremelyLowAffordableOccupied : Bool := false
  redevelopmentRequirements : Bool := false
  withinOakley : Bool := false
  countedRegional : Bool := false
  deriving Repr, ToJson, FromJson


def housingUnitRequirement (x : JobObligation) : Option (Nat × Nat) := do
  guard (x.verifiedOnFormerDuPontTract && x.calculatedYear ≥ 2014 && (x.calculatedYear-2014)%5 == 0)
  return (x.currentJobs-(if x.firstPlan then 0 else x.precedingJobs),40)

def orangeResidualBP (y : Nat) : List Nat :=
  if y == 1997 then [10000,0,0,0]
  else if y > 1997 then [5747,4147,48,58] else []

structure CountyUtilityData where
  fiscal : Nat := 2025
  chosenDistrict : Nat := 0
  debtRevenues : Nat := 0
  overrideRatePPM : Nat := 0
  oakleyAuditorCost : Nat := 0
  residualFundDollars : Nat := 0
  stateAssessedUnitary : Bool := false
  railwayCoveredThrough100_1 : Bool := false
  redevelopmentAgency : Bool := false
  secondClassResidual : Bool := false
  boeElectricGeneration : Bool := false
  currentOwnerPowerCertificate : Bool := false
  ownerAssessedOtherwise : Bool := false
  localCity : Bool := false
  enterpriseFunctionController2001 : Bool := false
  designated9734 : Bool := false
  healthDistrict : Bool := false
  transitDistrict : Bool := false
  districtServesMultipleCounties : Bool := false
  withinAffectedDistrict : Bool := false
  levies : List DebtLevyData := []
  rates : Option CountyRateData := none
  ordinary : Option Allot.Unitary := none
  utility : Option Allot.PowerTax := none
  prior : Option UtilityPriority := none
  development : Option UtilityDevelopment := none
  jobs : Option JobObligation := none
  deriving Repr, FromJson, ToJson

structure UnitaryDistribution where
  countywide : Bool
  excluded1988 : Bool
  rates : Option UnitaryRates
  generalSplit : Option CountyRatio
  debtRemaining : Option CountyRatio
  selectedDebtShare : Option CountyRatio
  discretionaryResidual : Bool
  residual : (List CountyRatio)
  developmentCounterfactual : Option Nat
  newConstructionAllocation : Option (List CountyRatio)
  redevelopmentConversion : Bool
  situs93 : Bool
  powerAllocation : Option UtilitySplit
  qualified : Bool
  oakley : Bool
  schoolDebt : Option CountyRatio
  localOverride : Option CountyRatio
  enterpriseDistrict : Bool
  housing : Option CountyRatio
  completeBy : Option California.Date
  deriving Repr, DecidableEq, ToJson

def utilityTaxes (x : CountyUtilityData) : UnitaryDistribution :=
  let plan := x.development.filter fun d => d.transmitted.valid && d.transmittalAndDescription
  let excluded := plan.any (fun p => p.july1987Plan && p.transmitted.stamp < 19880101)
  let base := x.fiscal ≥ 1988 && x.stateAssessedUnitary && !excluded
  let j := plan.filter fun p => base && p.july1990Plan && p.transmitted.stamp < 19910801 && x.fiscal ≥ 1990
  let k := plan.filter fun p => base && p.newConstructionPlan && p.countiesServed > 0 &&
    p.countiesServed ≤ 2 && p.transmitted.stamp < 20060101
  let l := base && x.fiscal ≥ 2010 && plan.any (fun p => p.subsidiaryBefore2007ServiceSince2007 &&
    p.jointRedevelopmentPlan && p.transmitted.stamp < 20110101)
  let u := x.utility.filter fun z => z.unit.fiscalStart == x.fiscal
  let unit := u.map fun z => {z with unit := {z.unit with section100kOrl := z.unit.section100kOrl || k.isSome || l}}
  let power := unit.bind fun z => powerProceeds z x.prior
  let oak := power.any (·.allocation.sectionNumber == "100.96")
  let qualified := power.any (·.allocation.sectionNumber == "100.95")
  let reserved := unit.any fun q => Allot.generalPlant q.unit || Allot.specialOak q.unit
  let situs := l || (!reserved && x.fiscal ≥ 2003 && x.boeElectricGeneration &&
    !x.currentOwnerPowerCertificate && !x.ownerAssessedOtherwise)
  let first := (x.ordinary.filter fun q => base && q.fiscal == x.fiscal &&
    q.subjectToGeneralCWithExclusions && q.priorNonDebtTotal > 0 && q.priorNonDebtShare ≤ q.priorNonDebtTotal &&
    q.priorQualifyingSecuredLeviesHere ≤ q.priorQualifyingSecuredLeviesCounty &&
    q.priorQualifyingSecuredLeviesCounty > 0).map Allot.weight
  let schools := (x.prior.filter fun p => qualified && priorValid p).map
    fun p => countyFraction (x.debtRevenues*p.school) p.allRevenue
  let overrideAmount := (x.rates.filter fun _ => oak).map fun d =>
    countyFraction (d.subjectValue*x.overrideRatePPM) 1000000
  let prior := if oak then overrideAmount else if qualified then schools else some (0,1)
  let debt := prior.bind fun a => if a.1 ≤ a.2*x.debtRevenues && (base || qualified || oak)
    then some (countyFraction (a.2*x.debtRevenues-a.1) a.2) else none
  let kshare := k.bind fun z => (x.prior.filter priorValid).map fun p =>
    [p.school,p.county,p.allRevenue-p.school-p.county].map fun n => countyFraction (n*z.situsAnnualCounterfactual) p.allRevenue
  let jobs := x.jobs.filter (fun z => oak && unit.any (fun q => q.unit.originalInService.stamp ≤ z.calculatedYear*10000+101))
  let houses := jobs.bind housingUnitRequirement
  let residual := x.secondClassResidual && x.fiscal ≥ 1992
  { countywide := base
    excluded1988 := excluded
    rates := (x.rates.filter fun _ => base || oak || qualified).bind (countyUnitaryRates x.fiscal)
    generalSplit := first.map fun p => countyFraction p.1 p.2
    debtRemaining := debt
    selectedDebtShare := debt.bind fun v => apportionedDebt v x.levies x.chosenDistrict
    discretionaryResidual := residual && x.fiscal < 1997
    residual := if residual then (orangeResidualBP x.fiscal).map fun n => countyFraction (x.residualFundDollars*n) 10000 else []
    developmentCounterfactual := j.map (·.situsAnnualCounterfactual)
    newConstructionAllocation := kshare
    redevelopmentConversion := l
    situs93 := situs
    powerAllocation := power
    qualified := qualified
    oakley := oak
    schoolDebt := schools
    localOverride := overrideAmount
    enterpriseDistrict := x.enterpriseFunctionController2001 && !(x.designated9734 || x.healthDistrict || x.transitDistrict)
    housing := houses
    completeBy := (jobs.filter fun _ => houses.isSome).map fun z => ⟨z.calculatedYear+10,1,1⟩ }

def applyUtilityTaxes (x : CountyUtilityData) := some (utilityTaxes x)
def electricSubdivision (oak : Bool) : CountyUtilityData :=
  {utility := some (Allot.highVoltage oak oak), stateAssessedUnitary := true,
   prior := some ⟨50,15,5,100⟩, jobs := some ⟨2024,800,480,true,false,true,true,true,false⟩,
   debtRevenues := 100000, overrideRatePPM := 300,
   rates := some ⟨1900000000,100000000,22000000,2000000,100000000,100000,1900000,100000000⟩}

def generalRateCase (revenue : Nat) : CountyUtilityData :=
  {stateAssessedUnitary := true, ordinary := some ⟨2025,true,revenue,200,1000,30,100⟩,
   levies := [⟨100,10,5,100,false⟩,⟨100,80,20,100,true⟩], debtRevenues := 400}

theorem revenue_split_changed_after_growth :
    (utilityTaxes (generalRateCase 1010)).generalSplit = some (202,1) ∧
    (utilityTaxes (generalRateCase 1021)).generalSplit = some (2043,10) ∧
    (utilityTaxes (generalRateCase 1021)).selectedDebtShare = some (400,3) := by decide +kernel

theorem oakley_priority_and_job_increment :
    (utilityTaxes (electricSubdivision true)).debtRemaining = some (70000,1) ∧
    (utilityTaxes (electricSubdivision true)).housing = some (320,40) ∧
    (utilityTaxes (electricSubdivision false)).schoolDebt = some (50000,1) ∧
    (utilityTaxes (electricSubdivision false)).rates.map (·.calculatedTax) = some (1100000,1) := by decide +kernel

theorem fractional_water_shares :
    (powerProceeds {Allot.highVoltage false false with firstRateRevenues := 1000001} none).map
      (fun p => countyFraction p.allocation.eachQualifyingWaterDistrict p.divisor) = some (300001,20) := by decide +kernel
def powerUnit100Rows (x : CountyUtilityData) : TradeRows :=
  let v := utilityTaxes x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let ordinary := v.countywide
  let alloc (a : Option CountyRatio) := fractionProjection a (fun (n,d) => (n,d))
  let d := x.levies[x.chosenDistrict]?
  let toFund (n : Nat) := alloc v.residual[n]?
  let plan := v.newConstructionAllocation
  let construction (n : Nat) := alloc (plan.bind fun shares => shares[n]?)

  [[ok ordinary],
   [traceIf ordinary "Separate countywide area"],
   [alloc (v.rates.map (·.total))],
   [alloc (v.rates.map (·.first))],
   [alloc (v.rates.map (·.forDebt))],
   [fractionProjection (x.rates.filter fun _ => v.rates.isSome) (fun z => (z.unitaryDebt,z.unitaryRoll))],
   [fractionProjection (x.rates.filter fun z => x.fiscal > 1988 && z.securedDebtPrecedingExcludingUnitary > 0) (fun z => (z.securedDebt-z.unitaryDebt,z.securedDebtPrecedingExcludingUnitary))],
   [alloc v.generalSplit],
   [fractionProjection x.ordinary (fun z => (102*z.priorNonDebtShare,100))],
   [ok (x.ordinary.any (fun z => 100*z.eligibleRevenue < 102*z.priorNonDebtTotal))],
   [ok (x.ordinary.any (fun z => 100*z.eligibleRevenue > 102*z.priorNonDebtTotal))],
   [alloc v.debtRemaining],
   [alloc (d.bind jurisdictionDebtWeight)],
   [alloc v.selectedDebtShare],
   [ok (d.any (·.firstDebtYear))],
   [ok x.rates.isSome],
   [cashProjection x.rates (fun z => z.securedAllLevy)],
   [cashProjection x.rates (fun z => z.localRollRestoringHomeExemptions+z.utilityRoll)],
   [ok x.redevelopmentAgency],
   [val (x.secondClassResidual && x.fiscal ≥ 1992) x.residualFundDollars],
   [ok v.discretionaryResidual],
   [val (x.secondClassResidual && x.fiscal == 1997) x.residualFundDollars],
   [ok (x.secondClassResidual && x.fiscal ≥ 1998)],
   [toFund 0],
   [toFund 1],
   [toFund 2],
   [toFund 3],
   [traceIf ordinary "Maintain amounts by state assessee"],
   [traceIf ordinary "One county bill for each state assessee"],
   [ok x.railwayCoveredThrough100_1],
   [ok v.excluded1988],
   [ok v.developmentCounterfactual.isSome],
   [cashProjection v.developmentCounterfactual (fun z => z)],
   [ok v.newConstructionAllocation.isSome],
   [ok v.newConstructionAllocation.isSome],
   [construction 0],
   [construction 1],
   [construction 2],
   [traceIf plan.isSome "Pro rata reductions outside protected recipients"],
   [ok v.redevelopmentConversion],
   [ok (v.redevelopmentConversion && x.fiscal == 2010)],
   [ok (x.fiscal ≥ 2007)],
   [ok (x.fiscal ≥ 2010)]]

def powerUnit100_9Rows (x : CountyUtilityData) : TradeRows :=
  let v := utilityTaxes x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok v.situs93],
   [traceIf v.situs93 "All value assigned to situs county and tax rate area"],
   [traceIf v.situs93 "Section 93 situs rates and ordinary area allocations"],
   [traceIf v.situs93 "Section 93 situs rates and ordinary area allocations"],
   [ok (x.currentOwnerPowerCertificate || x.ownerAssessedOtherwise)],
   [ok x.currentOwnerPowerCertificate],
   [ok x.ownerAssessedOtherwise]]

def powerUnit100_95Rows (x : CountyUtilityData) : TradeRows :=
  let v := utilityTaxes x
  let ok (b : Bool) := traceIf b "Applicable"
  let general := v.qualified
  let allocation := v.powerAllocation
  let project := x.utility.map (·.unit)
  let alloc (a : Option CountyRatio) := fractionProjection a (fun (n,d) => (n,d))
  let sliced (use : Bool) (f : Allot.Share → Nat) := fractionProjection (allocation.filter fun _ => use) (fun z => (f z.allocation,z.divisor))
  let plan := v.newConstructionAllocation
  let station := project.any fun q => match q.facility with | .substation .. => true | _ => false
  let side := project.any fun q => match q.facility with | .substation a _ => a ≥ 50000 | _ => false
  let volts := project.any fun q => match q.facility with | .substation _ a => a ≥ 50000 | _ => false
  let produced := project.any fun q => match q.facility with | .generation n => n ≥ 50000 | _ => false
  let line := project.any fun q => match q.facility with | .transmission n => n ≥ 200000 | _ => false
  let privateWater := x.utility.any (fun q => !q.waterByCity && q.waterDistrictCount == 0)
  let municipal (b : Bool) := sliced b (·.locality)
  let water (b : Bool) := sliced b (·.eachQualifyingWaterDistrict)
  let change := project.any (·.subsequentModificationOrEquivalentReplacement)
  let describe (b : Bool) := traceIf b "Utility describes assessed property to BOE, which forwards values and identification to auditor"

  [[ok general],
   [ok general],
   [alloc ((v.rates.filter fun _ => general).map (·.total))],
   [sliced general (·.priority)],
   [alloc (allocation.bind (·.schools))],
   [alloc (allocation.bind (·.countyShare))],
   [alloc (allocation.bind (·.districtShare))],
   [municipal general, water general],
   [ratioIf general 90 100],
   [municipal (general && x.localCity)],
   [municipal (general && !x.localCity)],
   [ratioIf general 10 100],
   [water general],
   [sliced general (·.municipalWater)],
   [ok (general && privateWater)],
   [municipal (general && privateWater && x.localCity)],
   [municipal (general && privateWater && !x.localCity)],
   [alloc v.schoolDebt],
   [traceIf general "Reduce nonrecipient shares proportionally as necessary"],
   [traceIf (general && x.districtServesMultipleCounties) "Spend near impacted communities in allocating county"],
   [traceIf (general && !x.districtServesMultipleCounties && x.withinAffectedDistrict) "Spend near affected communities"],
   [ok general],
   [ok general],
   [ok (station && (side || volts))],
   [ok side],
   [ok volts],
   [ok produced],
   [ok line],
   [ok (change || project.any (·.section100kOrl))],
   [ok change],
   [ok (project.any (·.section100kOrl) || plan.isSome || v.redevelopmentConversion)],
   [ok v.enterpriseDistrict],
   [ok (!v.enterpriseDistrict)],
   [ok x.designated9734],
   [ok x.healthDistrict],
   [ok x.transitDistrict],
   [describe general]]

def powerUnit100_96Rows (x : CountyUtilityData) : TradeRows :=
  let v := utilityTaxes x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let oak := v.oakley
  let allocation := v.powerAllocation
  let project := x.utility.map (·.unit)
  let alloc (a : Option CountyRatio) := fractionProjection a (fun (n,d) => (n,d))
  let sliced (use : Bool) (f : Allot.Share → Nat) := fractionProjection (allocation.filter fun _ => use) (fun z => (f z.allocation,z.divisor))
  let station := project.any fun q => match q.facility with | .substation .. => true | _ => false
  let side := project.any fun q => match q.facility with | .substation a _ => a ≥ 50000 | _ => false
  let volts := project.any fun q => match q.facility with | .substation _ a => a ≥ 50000 | _ => false
  let produced := project.any fun q => match q.facility with | .generation n => n ≥ 50000 | _ => false
  let line := project.any fun q => match q.facility with | .transmission n => n ≥ 200000 | _ => false
  let municipal (b : Bool) := sliced b (·.locality)
  let change := project.any (·.subsequentModificationOrEquivalentReplacement)
  let describe (b : Bool) := traceIf b "Utility describes assessed property to BOE, which forwards values and identification to auditor"

  [[ok oak],
   [ok oak],
   [alloc ((v.rates.filter fun _ => oak).map (·.total))],
   [ok oak],
   [ok oak],
   [sliced oak (·.priority)],
   [sliced oak (·.fire)],
   [municipal oak],
   [alloc (v.debtRemaining.filter fun _ => oak)],
   [alloc v.localOverride],
   [alloc (v.debtRemaining.filter fun _ => oak)],
   [traceIf oak "Reduce nonrecipient shares pro rata"],
   [val oak x.oakleyAuditorCost],
   [ok oak],
   [ok oak],
   [ok (x.utility.any (fun z => z.unit.oakley && z.unit.originalInService.stamp ≥ 20110101))],
   [ok (station && (side || volts))],
   [ok side],
   [ok volts],
   [ok produced],
   [ok line],
   [ok (oak && change)],
   [describe oak],
   [alloc v.housing],
   [ok v.housing.isSome],
   [ok (x.jobs.any (fun z => z.extremelyLowAffordableOccupied))],
   [ok (x.jobs.any (fun z => z.redevelopmentRequirements))],
   [day v.completeBy],
   [ok (x.jobs.any (fun z => z.withinOakley))],
   [ok (x.jobs.any (fun z => z.countedRegional))],
   [ok (x.jobs.any (fun z => z.verifiedOnFormerDuPontTract))],
   [ok (x.jobs.any (fun z => z.calculatedYear ≥ 2014 && (z.calculatedYear-2014)%5 == 0))],
   [alloc (v.housing.filter fun _ => x.jobs.any (!·.firstPlan))]]

def utilityAllocationCalcRule (k : String) (x : CountyUtilityData) : Option (Resolution UnitaryDistribution) := do
  guard (["CA:100@RTC100.20117101","CA:100.9@RTC100.9.2002571","CA:100.95@RTC100.95.20104332","CA:100.96@RTC100.96.20117102"].contains k)
  let r ← applyUtilityTaxes x
  return .onlyWhen true r r

theorem utilityAllocationCalc_exact (k : String) (x : CountyUtilityData) (r : UnitaryDistribution) :
    resolve (utilityAllocationCalcRule k) x = some r ↔ permits (utilityAllocationCalcRule k) x r :=
  prescribed_effect _ _ _

inductive UtilityAllocationQuestion where
  | powerUnit100 (facts : CountyUtilityData)
  | powerUnit100_9 (facts : CountyUtilityData)
  | powerUnit100_95 (facts : CountyUtilityData)
  | powerUnit100_96 (facts : CountyUtilityData)
  deriving Repr, ToJson, FromJson

def utilityAllocationPlan : UtilityAllocationQuestion → Plan TradeEffect
  | .powerUnit100 x => ⟨"CA:100@RTC100.20117101",powerUnit100Rows x⟩
  | .powerUnit100_9 x => ⟨"CA:100.9@RTC100.9.2002571",powerUnit100_9Rows x⟩
  | .powerUnit100_95 x => ⟨"CA:100.95@RTC100.95.20104332",powerUnit100_95Rows x⟩
  | .powerUnit100_96 x => ⟨"CA:100.96@RTC100.96.20117102",powerUnit100_96Rows x⟩

abbrev utilityAllocationRule := readPlan utilityAllocationPlan
theorem utilityAllocation_cases (k : String) (x : UtilityAllocationQuestion) (v : Judgments TradeEffect) :
    resolve (utilityAllocationRule k) x = some v ↔ permits (utilityAllocationRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
