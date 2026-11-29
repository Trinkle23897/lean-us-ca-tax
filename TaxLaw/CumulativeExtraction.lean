import TaxLaw.MobileOffsets
namespace TaxLaw.ResourceFee
open SourceReading Procedure Merchants Lean
inductive Compound where
 | lithium | oxide | chloride | bromide | hydroxideMonohydrate | butyl | carbonate
 deriving Repr, ToJson, FromJson
def perKilo : Compound → Nat
 | .lithium => 5323 | .oxide => 2473 | .chloride => 871 | .bromide => 425
 | .hydroxideMonohydrate => 880 | .butyl => 576 | .carbonate => 1000
def equivalentGrams (rows : List (Compound × Nat)) :=
 (rows.map (fun r => r.2*perKilo r.1)).sum
def lifetimeAt2025Rates (x : Nat) := 413*x+207*(x-20000000000)+206*(x-30000000000)
def lithiumTax (previous added : Nat) := lifetimeAt2025Rates (previous+added)-lifetimeAt2025Rates previous
theorem successive_quarters (p a b : Nat) :
 lithiumTax p a + lithiumTax (p+a) b = lithiumTax p (a+b) := by
 unfold lithiumTax lifetimeAt2025Rates; omega
theorem bracket_decomposition (p added : Nat) :
 let newTotal := p+added
 let low := min newTotal 20000000000 - min p 20000000000
 let high := (newTotal-30000000000)-(p-30000000000)
 lithiumTax p added = 413*low+620*(added-low-high)+826*high := by
 unfold lithiumTax lifetimeAt2025Rates; omega
theorem changed_owner (quantity : Nat) :
 lithiumTax 30000000000 quantity=826*quantity := by unfold lithiumTax lifetimeAt2025Rates; omega
structure Extraction where
 day : Date
 initialLifetimeLCEGrams : Nat
 firstQuarterAfterEffectivePermitOwnershipChange : Bool
 extractedKilograms : List (Compound × Nat)
 producerNaturalExtractionHere : Bool
 entireQuarterAndSingleOwnerBaselineVerified : Bool
 deriving Repr,ToJson,FromJson
structure Levy where
 openingGrams : Nat
 thisQuarterGrams : Nat
 nextQuarterGrams : Nat
 microDollars : Nat
 nominalDeadline : Date
 deriving Repr,ToJson,DecidableEq
def operation (x : Extraction) : Except String Levy := do
 if !x.day.valid2025 || !x.producerNaturalExtractionHere || !x.entireQuarterAndSingleOwnerBaselineVerified then
   throw "Check producer, ownership change, history, whole eligible quarter and 2025 rates."
 let p := if x.firstQuarterAfterEffectivePermitOwnershipChange then 30000000000 else x.initialLifetimeLCEGrams
 let v := equivalentGrams x.extractedKilograms
 return ⟨p,v,p+v,lithiumTax p v,HistoricalLevies.monthFollowingEnd x.day⟩
def producer (before : Nat) (change : Bool) : Extraction :=
 ⟨⟨2025,3,31⟩,before*1000000,change,[(.carbonate,2000)],true,true⟩
def measure : Extraction := {producer 29999 false with extractedKilograms:=[(.oxide,1000)]}
def name_47000 : Article "CA:47000" :=
  ⟨CivicProperty.institution "Lithium Extraction Tax Law."⟩
def producer_47002 : Article "CA:47002" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (inExteriorCalifornia,includingFederal,naturalMaterial,statutoryExtraction) := q
    (inExteriorCalifornia || includingFederal) && naturalMaterial && statutoryExtraction)⟩
def tax_47010 : Article "CA:47010" :=
  ⟨onFacts operation⟩
def convert_47015 : Article "CA:47015" :=
  ⟨onFacts equivalentGrams⟩
def displaced_47020 : Article "CA:47020" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (localProducerExtractionStorage,preservedSalesUseDistrict) := q
    localProducerExtractionStorage && !preservedSalesUseDistrict)⟩
def procedure_47060 : Article "CA:47060" :=
  ⟨CivicProperty.institution "Apply Fee Collection Procedures Law to the department, tax and producers."⟩
def filing_47070 : Article "CA:47070" :=
  ⟨onFacts (fun day : Date => (HistoricalLevies.monthFollowingEnd day,true))⟩
def regulate_47080 : Article "CA:47080" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (withinPart,emergency,prescribedProcedure) := q
    withinPart && (!emergency || prescribedProcedure))⟩
def documents_47090 : Article "CA:47090" :=
  ⟨onFacts (fun q : Bool × Nat =>
    let (producerSubject,year) := q
    (producerSubject,California.Date.mk year 9 1))⟩
def allocation_47100 : Article "CA:47100" :=
  ⟨onFacts (fun q : Nat × Bool =>
    let (netFromCounty,imperial) := q
    (80*netFromCounty,20*netFromCounty,imperial,if imperial then 24*netFromCounty else 0,100))⟩
def opening_47110 : Article "CA:47110" :=
  ⟨onFacts (fun q : Date × Nat =>
    let (firstRevenue,frequencyPerQuarter) := q
    (SalesAct.nextQuarter firstRevenue,frequencyPerQuarter≤1))⟩
def legislature_47115 : Article "CA:47115" :=
  ⟨onFacts (fun year : Nat => if year≥2027 then some (California.Date.mk year 4 1) else none)⟩
end TaxLaw.ResourceFee
