import TaxLaw.CompanyBusinessTests
import TaxLaw.CorporateMethodChoices

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
inductive UtilityProperty where
  | other | powerWaterSewer | localGasSteam | telephoneOrStatutorySatellite | gasSteamPipeline
  deriving Repr, ToJson, FromJson, DecidableEq

structure DepreciatedBuilding where
  building : Machine.Building
  asset1250 : Bool := true
  residentialBuildingOrStructure : Bool := true
  domesticOrPossession : Bool := true
  comparableForeignAcceleration : Bool := false
  general150Allowance : Nat := 0
  general200Allowance : Nat := 0
  foreignAllowance : Nat := 0
  constructionBeganPre1971 : Bool := false
  pre1971WorkOrFinancingBoundContinuouslyFromJan1 : Bool := false
  acquiredAfter1970 : Bool := true
  purchaseOrFinancingBoundContinuouslyFromDec31 : Bool := false
  becameDepreciableAfter1970FollowingNonqualifyingUse : Bool := false
  predominantUse : UtilityProperty := .other
  governmentApprovedRates : Bool := false
  consistentWithinFirstTwoThirds : Bool := false
  separateFTBReasonableMethod : Bool := false
  deriving Repr, ToJson, FromJson

def regulatedUtility (x : DepreciatedBuilding) :=
  x.predominantUse != .other && x.governmentApprovedRates

def residentialBuilding (x : DepreciatedBuilding) :=
  x.residentialBuildingOrStructure && x.building.fromDwellings≤x.building.grossImputingOwnerUse &&
    x.building.grossImputingOwnerUse>0 && x.building.fromDwellings*5≥x.building.grossImputingOwnerUse*4

inductive BuildingLimit where
  | outside | ordinary | newHousing | formerContract | used | usedLongLife
  deriving Repr, DecidableEq

def buildingLimit (x : DepreciatedBuilding) : BuildingLimit :=
  let newUse := x.building.newBuilding && !x.becameDepreciableAfter1970FollowingNonqualifyingUse
  let rental := residentialBuilding x
  if !x.asset1250 || regulatedUtility x then .outside
  else if !newUse && x.acquiredAfter1970 && !x.purchaseOrFinancingBoundContinuouslyFromDec31 then
    if rental && x.building.usefulLife≥20 then .usedLongLife else .used
  else if x.constructionBeganPre1971 || x.pre1971WorkOrFinancingBoundContinuouslyFromJan1 then .formerContract
  else if newUse && rental && (x.domesticOrPossession || x.comparableForeignAcceleration) then .newHousing
  else .ordinary

def realDecliningPercent (x : DepreciatedBuilding) : Nat :=
  match buildingLimit x with
  | .ordinary => 150
  | .used => 0
  | .usedLongLife => 125
  | _ => 200

def foreignCap (x : DepreciatedBuilding) : Option Nat :=
  if buildingLimit x == .newHousing && !x.domesticOrPossession &&
      x.general150Allowance<x.foreignAllowance && x.foreignAllowance<x.general200Allowance
  then some x.foreignAllowance else none

def buildingRows (x : DepreciatedBuilding) : List Finding :=
  let k := buildingLimit x
  let ins := instructionIf
  let regular := k == .ordinary
  let newRental := k == .newHousing
  let dwelling := residentialBuilding x
  let old := k == .formerContract
  let used := k == .used
  let life20 := k == .usedLongLife
  [ins regular "Use the special real property list in place of §24349(b).",
   ins regular "Straight line.",
   countIf regular 150,
   ins (regular && x.consistentWithinFirstTwoThirds) "Consistent method within cumulative 150% declining-balance limits for the first two-thirds.",
   ins regular "Preserve independently allowable §24349(a) deductions.",
   ins newRental "Use §24349(b) this year.",
   ins (dwelling && (x.domesticOrPossession || x.comparableForeignAcceleration)) "Qualifying location.",
   optionalAmount (foreignCap x) ++ ins newRental "Original use with taxpayer.",
   ratioIf (x.building.grossImputingOwnerUse>0) x.building.fromDwellings x.building.grossImputingOwnerUse ++ ins dwelling "At least 80% from §24354.2(c)(3) dwelling units. Include owner rental value.",
   ins newRental "Recomputing on this basis is not an accounting method change.",
   ins old "Use the methods of §24349(b) in place of subdivision (a).",
   ins (old && x.constructionBeganPre1971) "Pre-1971 construction, reconstruction or erection.",
   ins (old && x.pre1971WorkOrFinancingBoundContinuouslyFromJan1) "Binding written construction or permanent financing grandfather.",
   ins used "Used §1250(c) property under subdivision (d).",
   ins used "Allow straight line.",
   ins (used && x.separateFTBReasonableMethod) "Allow FTB-determined reasonable alternative subject to exclusions.",
   ins used "Exclude declining balance.",
   ins used "Exclude sum of years' digits.",
   ins used "Exclude methods relying solely on §24349(b)(4) or §24354.1(a)(3).",
   ins life20 "Used residential property with life of at least 20 years.",
   ins life20 "Allow straight line.",
   countIf life20 125,
   ins (life20 && x.separateFTBReasonableMethod) "Allow FTB-determined reasonable alternative subject to exclusions.",
   ins life20 "Exclude sum of years' digits.",
   ins life20 "Exclude declining balance above 125% of straight line.",
   ins life20 "Exclude methods relying solely on the cumulative-allowance tests.",
   ins (x.asset1250 && x.becameDepreciableAfter1970FollowingNonqualifyingUse) "Treat prior use as other than original taxpayer use.",
   ins (x.asset1250 && x.acquiredAfter1970 && x.purchaseOrFinancingBoundContinuouslyFromDec31) "December 31, 1970 acquisition or permanent-financing contract displaces (d) and (e).",
   ins (regulatedUtility x) "Public utility property excluded.",
   ins (x.predominantUse == .powerWaterSewer) "Electricity, water or sewage.",
   ins (x.predominantUse == .localGasSteam) "Local gas or steam distribution.",
   ins (x.predominantUse == .telephoneOrStatutorySatellite) "Telephone or authorized Communications Satellite Corporation service.",
   ins (x.predominantUse == .gasSteamPipeline) "Pipeline gas or steam.",
   ins (regulatedUtility x) "Government or utility commission established or approved the rates."]

def usedRentalCA (n : Nat) : DepreciatedBuilding :=
  { building := ExpenseLaw.housingPart n }

def newForeignRental : DepreciatedBuilding :=
  { building := ⟨true,20,100000,80000⟩, domesticOrPossession := false,
    comparableForeignAcceleration := true, general150Allowance := 4000,
    general200Allowance := 6000, foreignAllowance := 4700 }

theorem residential_and_foreign_limits :
    realDecliningPercent (usedRentalCA 79999) = 0 ∧
    realDecliningPercent (usedRentalCA 80000) = 125 ∧
    foreignCap newForeignRental = some 4700 ∧
    realDecliningPercent {newForeignRental with comparableForeignAcceleration := false} = 150 ∧
    realDecliningPercent {newForeignRental with becameDepreciableAfter1970FollowingNonqualifyingUse := true} = 125 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
