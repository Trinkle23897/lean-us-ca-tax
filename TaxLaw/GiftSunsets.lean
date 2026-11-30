import TaxLaw.DesignationRules
namespace TaxLaw.IncomeDeductionsLaw
open Lean Checkoff CodeConstructionLaw

structure TestYear where
  firstForm : Nat
  year : Nat
  boardEstimate? : Option (Nat × Nat)
  deletionEffective? : Option Date
  otherRepeal? : Option Date
  previousMinimum : Nat
  changeFactorPPM : Nat
  cpiReceived? : Option Date
  coveredBy18873 : Bool
  controllingMinimum? : Option Nat
  existingDesignations : Nat
  deriving Repr, FromJson, ToJson

def conditionalDeleted (f : Fund) (x : TestYear) :=
  conditionalExpiry f && x.deletionEffective?.any (fun d => d.valid && d.stamp < 20280101 && d.year ≤ x.year)

def repealOn (f : Fund) (x : TestYear) : Option Date :=
  x.otherRepeal?.orElse fun _ =>
    if conditionalDeleted f x then none
    else (ordinaryCutoff f x.firstForm).map fun y => ⟨y,if conditionalExpiry f then 1 else 12,1⟩

def scanFrom (f : Fund) (x : TestYear) : Nat :=
  match f with
  | .seniors | .advocacy => 0
  | .endangered | .food => 2006
  | .dementia => 2019
  | .breast | .coast => 2018
  | .officers => (x.deletionEffective?.map (fun d => d.year+1)).getD 0
  | .firefighters => (x.deletionEffective?.map (fun d => d.year)).getD 0
  | _ => x.firstForm+1

def testDue (f : Fund) (x : TestYear) :=
  scanFrom f x > 0 && x.year ≥ max x.firstForm (scanFrom f x) &&
  (!conditionalExpiry f || conditionalDeleted f x) &&
  !(repealOn f x).any (fun d => x.year ≥ d.year)

def indexedGrantMinimum (x : TestYear) :=
  (x.previousMinimum*x.changeFactorPPM+500000)/1000000

def indexYear (f : Fund) (x : TestYear) :=
  if f == .officers then scanFrom f x else x.firstForm+2

def usableGrantIndex (x : TestYear) :=
  x.changeFactorPPM > 0 && x.previousMinimum > 0 &&
  x.cpiReceived?.any (fun d => d.valid && d.year == x.year && d.stamp ≤ x.year*10000+801)

/-- Preserve the literal article schedule and the distinct chapter floor.
    Section 18898(c)(1) refers twice to the same year. For school supplies
    report the prior-year calculation, but require a verified figure for use. -/
def writtenMinimum (f : Fund) (x : TestYear) : Option Nat :=
  if [Fund.supplies,.officers,.parks].contains f then
    if x.year == indexYear f x then some 250000
    else if x.year > indexYear f x && usableGrantIndex x && f != .supplies then some (indexedGrantMinimum x)
    else none
  else articleMinimum f 250000

def selectedMinimum (f : Fund) (x : TestYear) : Option Nat :=
  if !testDue f x then none else
  x.controllingMinimum?.orElse fun _ =>
    let explicit := writtenMinimum f x
    if x.coveredBy18873 && defaultMinimum x.year x.firstForm != explicit then none else explicit

def failure? (f : Fund) (x : TestYear) : Option Bool := do
  let m ← selectedMinimum f x
  let (reported,remaining) ← x.boardEstimate?
  return reported+remaining < m

theorem threshold_inclusive (f : Fund) (x : TestYear) (a b : Nat)
    (obs : x.boardEstimate? = some (a,b)) (minimum : selectedMinimum f x = some (a+b)) :
    failure? f x = some false := by simp [failure?, minimum, obs]

def projected (f : Fund) (x : TestYear) : EstimateLine :=
  let total? := x.boardEstimate?.map fun (a,b) => a+b
  baseLine (testDue f x && total?.isSome) (total?.getD 0) ++
  missingEstimate (testDue f x && total?.isNone) "Obtain the board's estimate from amounts known and expected."

def sunsetRows (f : Fund) (x : TestYear) : List EstimateLine :=
  let date := repealOn f x
  let due := testDue f x
  let round := usableGrantIndex x && x.year > indexYear f x
  let nominal := date.getD ⟨x.year,1,1⟩
  let endDate := quarterDate date.isSome (if f == .als then nominal else ⟨nominal.year,1,1⟩) ++
    quarterDate date.isSome nominal
  let sept := quarterDate due ⟨x.year,9,1⟩
  let cut := selectedMinimum f x
  let minimum := baseLine cut.isSome (cut.getD 0) ++ missingEstimate (due && cut.isNone)
    "Confirm the article's start, any indexing and the §18873 minimum before excluding this fund."
  let failure := failure? f x == some true
  let stop := quarterDate failure ⟨x.year,1,1⟩ ++
    quarterDate (failure && !conditionalExpiry f && f != .parks) ⟨x.year,12,1⟩ ++
    taxLine failure "Stop for taxable years beginning on or after the first date."
  let continuing := baseLine (failure || (date.isSome && x.year ≥ nominal.year)) x.existingDesignations ++
    taxLine (x.existingDesignations > 0) "Continue prior transfers under the pre-repeal provisions."
  let next := taxLine due "Determine the required minimum for the next calendar year."
  let adjust := quarterDate (if f == .officers then x.year ≥ 2005 else x.year ≥ x.firstForm+3) ⟨x.year,9,1⟩
  let product := baseLine round (indexedGrantMinimum x) ++
    missingEstimate (round && f == .supplies) "Prior-year reading shown. §18898(c)(1) itself repeats the current year."
  let inflation := quarterDate (x.year > indexYear f x) ⟨x.year,8,1⟩ ++
    taxLine round "Use all-items California CPI under §17041(h), rounded to the nearest dollar."
  let standard := [endDate,sept ++ projected f x,stop,minimum]
  match f with
  | .advocacy => [endDate ++ taxLine true "Specific repeal overrides §§18873(c) and 18874."]
  | .firefighters =>
    [endDate,sept ++ projected f x ++ stop,minimum,continuing,
     taxLine true "California Fire Foundation publishes each year's distributions by category."]
  | .officers =>
    [endDate,taxLine (conditionalDeleted f x) "Apply the contingent minimum rules.",sept,next,
     taxLine due "Notify the Peace Officers’ Memorial Commission in writing.",projected f x,stop,
     minimum,adjust,product,inflation,continuing]
  | .supplies =>
    [endDate,sept,next,taxLine due "Notify Social Services in writing.",projected f x,stop,
     minimum,adjust,product,inflation,continuing]
  | .parks => [sept,next,projected f x,stop,minimum,adjust,product,inflation,continuing]
  | .pediatric | .breast | .food | .cancer | .animals => standard ++ [continuing]
  | _ => standard

def sampleGrantYear : TestYear :=
  ⟨2022,2025,some (225000,24999),none,none,250000,1020000,some ⟨2025,7,30⟩,true,none,50000⟩

theorem alternative_fund_minima :
    failure? .parkinson sampleGrantYear = some true ∧
    failure? .coast sampleGrantYear = none ∧
    failure? .coast {sampleGrantYear with controllingMinimum? := some 200000} = some false ∧
    failure? .officers sampleGrantYear = none ∧
    writtenMinimum .parks sampleGrantYear = some 255000 ∧
    writtenMinimum .supplies sampleGrantYear = none := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
