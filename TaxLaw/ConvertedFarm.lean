import TaxLaw.ReplacementTax
namespace TaxLaw.Rebuilding
open Lean
open Quoted Conditional Disposition
set_option maxRecDepth 20000
-- §1033(e) concerns gain on productive animals. §451(g)
-- cash-basis farm receipt deferral is a different election.
structure Herd where
  usualSales : Nat
  disposed : Nat
  onlyWeather : Bool
  draftBreedingDairyAndNotPoultry : Bool
  inDesignatedFederalReliefAreaBecauseOfTheseConditions : Bool
  sameWeatherContinuesBeyondThreeYears : Bool
  sameUseInfeasibleFromWeather : Bool
  sameUseInfeasibleFromContamination : Bool
  farmingReplacement : Bool
  realty : Bool
  actualRegionalIRSEnd : Option Date
  actualFTBEnd : Option Date
  deriving FromJson, ToJson, Repr

def storm (h : Herd) : Weather :=
  ⟨h.onlyWeather,h.draftBreedingDairyAndNotPoultry,h.usualSales,h.disposed,
    h.inDesignatedFederalReliefAreaBecauseOfTheseConditions,h.sameWeatherContinuesBeyondThreeYears⟩

def changeUse (h : Herd) : Substitute :=
  ⟨h.sameUseInfeasibleFromWeather || h.sameUseInfeasibleFromContamination,
    h.sameUseInfeasibleFromWeather,h.sameUseInfeasibleFromContamination,h.farmingReplacement,h.realty⟩

def extraTime (w : Weather) := 0 < animalCount w && (weatherTerms w).2.2

theorem livestock_exception (h : Herd) :
    let w := storm h
    (involuntary (.livestockWeather w) ↔
       h.onlyWeather ∧ h.draftBreedingDairyAndNotPoultry ∧ h.usualSales < h.disposed) ∧
    (animalCount w ≠ 0 → h.usualSales + animalCount w = h.disposed) ∧
    (specialFarmUse (changeUse h) ↔ h.farmingReplacement ∧
       (h.sameUseInfeasibleFromContamination ∨ (h.sameUseInfeasibleFromWeather ∧ !h.realty))) ∧
    involuntary .livestockDisease ∧ involuntary .irrigationAcreageFederal := by
  simp [involuntary,storm,animalCount,specialFarmUse,changeUse]; grind

theorem regional_extension (w : Weather) (h : 0 < animalCount w ∧ w.federalAssistance) :
    interpret (.implication livestockExtra) (some true) (given w.continuesBeyondThree) =
        implied w.continuesBeyondThree ∧
    (extraTime w ↔ w.continuesBeyondThree) ∧
    (weatherTerms w).2.1 = 4 := by
  refine ⟨consequences livestockExtra (by decide) _,?_⟩
  simp [extraTime,weatherTerms,h.1,h.2]

def outsideDate (w : Weather) (grant : Option Date) : Option Nat :=
  if animalCount w == 0 then none else
  let endDate : Nat := if w.federalAssistance then 20291231 else 20271231
  some (if extraTime w then max endDate (grant.map (fun d => d.stamp) |>.getD endDate) else endDate)

theorem relief_not_automatic (w : Weather) (h : extraTime w) :
    outsideDate w none = some 20291231 ∧
    ∀ d : Date, outsideDate w (some d) = some (max 20291231 d.stamp) := by
  have k := h
  simp [extraTime,weatherTerms] at k
  simp [outsideDate,h,k.2.1,show animalCount w ≠ 0 by omega]

structure DairyResult where
  eligibleAnimals : Nat
  sameUseUnderSpecialRule : Bool
  beyondFourPermitted : Bool
  lastFederal : Option Nat
  lastCalifornia : Option Nat
  deriving Repr, ToJson

def affected (s : Herd) : Except String DairyResult :=
  let w := storm s
  let late := fun (d : Date) => extraTime w && d.valid && d.stamp > 20291231
  if s.actualRegionalIRSEnd.all late && s.actualFTBEnd.all late then
    .ok ⟨animalCount w,0 < animalCount w && specialFarmUse (changeUse s),
       extraTime w,outsideDate w s.actualRegionalIRSEnd,outsideDate w s.actualFTBEnd⟩
  else .error "Weather alone does not establish approval. Verify agency, relief area, continuing conditions and actual date."

def cattle (contaminated : Bool) : Herd :=
  ⟨20,57,true,true,true,true,true,contaminated,true,true,some ⟨2030,12,31⟩,none⟩

def controlled : Target := ⟨[5000,15000],[25000,25000],[185001],800,1000,800,1000⟩
def ranch (ownsStock late : Bool) : Land :=
  ⟨CorpContact.ordinaryFiling Cases.company,true,true,true,⟨2025,7,23⟩,none,
   if late then ⟨2028,1,1⟩ else ⟨2027,12,31⟩,300000,200000,280000,true,true,true,
   if ownsStock then some controlled else none,false,none,true,true,none,none⟩
def minority := {ranch true false with stock := some {controlled with nonvotingShares := 799}}
def boughtBack (ok : Bool) :=
  {ranch true false with
    sellerRelated267Or707 := true,
    sellerAcquiredFromUnrelated := if ok then some ⟨2025,8,1⟩ else none}
def oneExtension := {ranch true true with latestApprovedFTB := some ⟨2028,3,1⟩}

theorem third_year (ca : Bool) :
    (liability ca (ranch true true)).deferred = 0 ∧
    (liability ca (ranch false true)).deferred = 80000 ∧
    (liability ca (ranch true false)).deferred = 80000 ∧
    (liability ca minority).deferred = 0 := by
  cases ca <;> decide

theorem extension_only_here :
    (liability false oneExtension).recognized = 100000 ∧
    (liability true oneExtension).recognized = 20000 := by decide
end TaxLaw.Rebuilding
