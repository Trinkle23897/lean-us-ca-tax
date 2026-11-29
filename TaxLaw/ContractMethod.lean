import TaxLaw.ErosionItems
namespace TaxLaw.Alt
open Lean SourceReading
open California (Date)

/-- The general §56(a)(1) allowance on tangible §167 property.
    Rates and conventions outside this provision are independent. -/
structure Asset where
  placed : Nat
  otherwiseDepreciable167 : Bool
  excluded168orTransition : Bool
  reformElection : Bool
  section1250 : Bool
  straightLineRegular : Bool
  alreadySwitched : Bool
  straightAllowance : Nat
  declining150 : Nat

def usedADS (year : Nat) := year ≤ 1998 |> decide

def deduction56 (p : Asset) : Option (Bool × Bool × Nat) :=
  if !p.otherwiseDepreciable167 || p.excluded168orTransition ||
      (p.placed < 1987 && !p.reformElection) then none else
  let straight := p.section1250 || p.straightLineRegular || p.alreadySwitched ||
    p.straightAllowance > p.declining150
  some (usedADS p.placed,straight,if straight then p.straightAllowance else p.declining150)

def pollutionPeriod (placed : Nat) : Option Bool :=
  if 1987 ≤ placed then some (usedADS placed) else none

/-- Costs are estimates as of the first close. Townhouses are
    separate buildings. Qualified site improvements are included.
    Excludes shipbuilding, special methods, waivers and transfers. -/
structure Contract where
  firstDayOfTaxYear : Date
  lastDayOfTaxYear : Date
  entered : Date
  completedInEntryYear : Bool
  estimatedTotal : Nat
  costAtMostFourUnitHomes : Nat
  costAllResidential : Nat
  estimatedMonths : Nat
  receipts448c : Bool
  prohibitedShelter : Bool
  constructionAndEstimatesConfirmed : Bool
  deriving Repr, ToJson, FromJson

def homeContract (p : Contract) := 5*p.costAtMostFourUnitHomes ≥ 4*p.estimatedTotal |> decide
def residential (p : Contract) := 5*p.costAllResidential ≥ 4*p.estimatedTotal |> decide
def expanded (p : Contract) := p.firstDayOfTaxYear.stamp > 20250704 |> decide

def isExcepted (p : Contract) :=
  if expanded p then residential p else homeContract p

def smallContract (p : Contract) :=
  !p.prohibitedShelter && p.receipts448c && p.estimatedMonths ≤ 24

def mustCapitalize (p : Contract) :=
  isExcepted p && (!p.receipts448c || p.estimatedMonths >
    (if expanded p && !homeContract p then 36 else 24))

def validContract (p : Contract) :=
  p.firstDayOfTaxYear.valid2025 && p.lastDayOfTaxYear.valid && p.entered.valid &&
  p.firstDayOfTaxYear.stamp ≤ p.entered.stamp && p.entered.stamp ≤ p.lastDayOfTaxYear.stamp &&
    p.lastDayOfTaxYear.stamp < p.firstDayOfTaxYear.stamp+10000 &&
    p.costAtMostFourUnitHomes ≤ p.costAllResidential && p.costAllResidential ≤ p.estimatedTotal &&
    p.estimatedTotal > 0 && p.estimatedMonths > 0 && p.constructionAndEstimatesConfirmed

structure Selected where
  longTerm : Bool
  expandedResidentialException : Bool
  residentialOutsideMandatoryPCM : Bool
  regularMinimumPCMpercent : Nat
  article56RequiresPCM : Bool
  simplifiedAllocationForAMT : Bool
  mandatory263AUnder460e1 : Bool
  deriving DecidableEq, ToJson, Repr

def requiredMethod (p : Contract) : Selected :=
  let long := !p.completedInEntryYear
  let amt := long && !isExcepted p
  let pct := if !amt || smallContract p then 0 else if residential p then 70 else 100
  ⟨long,expanded p,long && isExcepted p,pct,amt,amt && smallContract p,long && mustCapitalize p⟩

def contractException : Article "US:460" := ⟨direct validContract requiredMethod⟩

def buildingTest (p : Contract) : Except String Selected :=
  if validContract p then .ok (requiredMethod p)
  else .error "Review estimates, statutory categories, and the taxable year in which the construction contract began"

def firstPeriod (after : Bool) : Contract :=
  ⟨if after then ⟨2025,8,1⟩ else ⟨2025,1,1⟩, ⟨2025,12,31⟩, ⟨2025,8,20⟩,
   false,1000000,0,800000,30,true,false,true⟩

theorem period_not_signature :
    (firstPeriod false).entered = (firstPeriod true).entered ∧
    requiredMethod (firstPeriod false) = ⟨true,false,false,70,true,false,false⟩ ∧
    requiredMethod (firstPeriod true) = ⟨true,true,true,0,false,false,false⟩ := by decide +kernel

theorem smaller_contract (p : Contract) (crossYear : p.completedInEntryYear = false)
    (notExcluded : isExcepted p = false) (small : smallContract p = true) :
    (requiredMethod p).regularMinimumPCMpercent = 0 ∧
    (requiredMethod p).article56RequiresPCM = true := by
  simp [requiredMethod,small,notExcluded,crossYear]

end TaxLaw.Alt
