import TaxLaw.WagesAbroad
namespace TaxLaw.International
open Lean SourceReading

-- Reg. §1.937-1. Counts include the permitted deemed days.
-- The 60-days-in-each-year condition excludes the special
-- 30-day travel credit. Nonresident aliens have a separate route.
structure IslandYear where
  usCitizenOrResidentOtherwise : Bool
  islandDays : Nat
  islandDays2024 : Nat
  islandDays2023 : Nat
  meetsAllThreeMinimumsExcludingTravelCredit : Bool
  usDays : Nat
  usEarnedIncome : Nat
  noSignificantUSConnection : Bool
  territoryPresenceTestForNonresidentAlien : Bool
  noTaxHomeOutside : Bool
  noCloserConnectionElsewhere : Bool
  deriving Repr, ToJson, FromJson
def alternatives (y : IslandYear) : List Bool :=
  if !y.usCitizenOrResidentOtherwise then [y.territoryPresenceTestForNonresidentAlien] else
    [y.islandDays ≥ 183,
     y.islandDays+y.islandDays2024+y.islandDays2023 ≥ 549 &&
       y.islandDays ≥ 60 && y.islandDays2024 ≥ 60 && y.islandDays2023 ≥ 60 &&
       y.meetsAllThreeMinimumsExcludingTravelCredit,
     y.usDays ≤ 90,y.usEarnedIncome ≤ 3000 && y.islandDays > y.usDays,
     y.noSignificantUSConnection]
def ordinaryIsland (x : IslandYear) :=
  (alternatives x).any id && x.noTaxHomeOutside && x.noCloserConnectionElsewhere
theorem days_alone (p : IslandYear) (h : !p.noTaxHomeOutside || !p.noCloserConnectionElsewhere) :
    ordinaryIsland p = false := by simp [ordinaryIsland] at *; grind
inductive Position8898 where
  | arrivedAfterUSFiling | departedAfterIslandFilingAsUSPerson
  | puertoOrSamoaAfterPriorRequiredMirror | other
  deriving DecidableEq, Repr, ToJson, FromJson
def report8898 (gross : Nat) (p : Position8898) := gross > 75000 && p != .other
def residentIsland : Article "US:937" :=
  ⟨direct (fun _ : IslandYear × Nat × Position8898 => true)
     (fun (y,income,p) => (ordinaryIsland y,report8898 income p))⟩
def obligation7654 : Article "US:7654" :=
  ⟨direct (fun x : Bool × Possession × Int => x.1 && x.2.1 != .puertoRico)
    (fun (_,p,collectionsNetCreditsRefunds) => (p,collectionsNetCreditsRefunds,"atLeastOnceAYear"))⟩
def failure6688 : Article "US:6688" :=
  ⟨direct (fun x : Bool × Bool × Nat => x.1 && x.2.1)
     (fun (_,_,failuresNotExcused) => 1000*failuresNotExcused)⟩

structure IslandPay where
  area : Possession
  bonaFideYear : Bool
  effective931Agreement : Bool
  usCitizenDepartingAfterTwoYears : Bool
  originatedThereNonUS : Nat
  priorToChangeFromPuerto : Nat
  otherECIOfSpecifiedIslandsOnly : Nat
  federalGovernmentServices : Nat
  deriving Repr, ToJson, FromJson
def under931 (x : IslandPay) :=
  x.bonaFideYear && x.effective931Agreement && x.area != .virginIslands && x.area != .puertoRico
def islandEarnings (x : IslandPay) :=
  if under931 x then x.originatedThereNonUS+x.otherECIOfSpecifiedIslandsOnly
  else if x.area == .puertoRico then
    if x.bonaFideYear then x.originatedThereNonUS else
    if x.usCitizenDepartingAfterTwoYears then min x.priorToChangeFromPuerto x.originatedThereNonUS else 0
  else 0
def excludeOcean : Article "US:931" :=
  ⟨direct under931 (fun p => (islandEarnings p,true))⟩
def puertoRico : Article "US:933" :=
  ⟨direct (fun x => x.area == .puertoRico) (fun p => (islandEarnings p,true))⟩
theorem government_outside (e : IslandPay) (salary : Nat) :
    islandEarnings {e with federalGovernmentServices := salary} = islandEarnings e := rfl

structure IslandTest where
  days : IslandYear
  territory : Possession
  eligibleLocalOnly : Nat
  additionalLocallyConnectedOnly : Nat
  federalSalary : Nat
  otherWorld : Nat
  position : Position8898
  noSpecialMoveOrSourceOverlap : Bool
  deriving Repr, ToJson, FromJson
structure TerritoryResult where
  presenceRoutes : List Bool
  bonaFide : Bool
  exclude : Nat
  incomeRemaining : Nat
  report8898 : Bool
  deriving DecidableEq, Repr, ToJson
def islandCheck (x : IslandTest) : Except String TerritoryResult := do
  let y := x.days
  if !x.noSpecialMoveOrSourceOverlap || !y.usCitizenOrResidentOtherwise ||
    (x.territory != .samoa && x.territory != .puertoRico) ||
    y.usDays > 365 || y.islandDays > 365 || y.islandDays2024 > 366 || y.islandDays2023 > 365 then
    throw "Only verified full-year standard presence, connection and source findings for US persons in American Samoa or Puerto Rico. Resolve mirror-code territory, moves, transportation, gains and other exceptions separately."
  let ok := ordinaryIsland y
  let income := x.eligibleLocalOnly+x.additionalLocallyConnectedOnly+x.federalSalary+x.otherWorld
  let skip := islandEarnings ⟨x.territory,ok,x.territory == .samoa,false,x.eligibleLocalOnly,
        0,x.additionalLocallyConnectedOnly,x.federalSalary⟩
  return ⟨alternatives y,ok,skip,income-skip,report8898 income x.position⟩
def acrossOcean (last : Nat) (pacific := true) : IslandTest :=
  ⟨⟨true,160,210,last,true,140,4000,false,false,true,true⟩,
    if pacific then .samoa else .puertoRico,80000,16000,7000,18000,.other,true⟩
end TaxLaw.International
