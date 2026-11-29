import TaxLaw.HotelClearance
namespace TaxLaw.Levy
open SourceReading Procedure Merchants Lean
def groceryName : Article "CA:7284.8" :=
  ⟨onFacts (fun _ : Unit => "Keep Groceries Affordable Act of 2018")⟩
def legislatureView : Article "CA:7284.9" :=
  ⟨onFacts (fun _ : Unit => "Legislative finding of statewide concern and intent to occupy the field")⟩
structure Goods where
  humanFoodBeverageIngredientOrItsPackaging : Bool
  statutoryAlcoholCannabisProductTobaccoCigaretteOrElectronic : Bool
  cannabisItself : Bool
  deriving ToJson, Repr, FromJson
def groceries (revised : Bool) (x : Goods) :=
  x.humanFoodBeverageIngredientOrItsPackaging && !x.statutoryAlcoholCannabisProductTobaccoCigaretteOrElectronic &&
    !(revised && x.cannabisItself)
def originalGroceries : Article "CA:7284.10" := ⟨onFacts (groceries false)⟩
def secondGroceries : Article "CA:7284.10" := ⟨onFacts (groceries true)⟩
def activeOn (d : Date) := civilDay d ≥ civilDay ⟨2018,6,28⟩ && d.year < 2031
def endAct : Article "CA:7284.16" :=
  ⟨direct (fun d : Date => d.year ≥ 2031) (fun _ => "Inoperative and repealed")⟩
def construction : Article "CA:7284.13" :=
  ⟨onFacts (fun _ : Unit => "Liberal construction to effectuate intent, policy and purposes")⟩
def remainder : Article "CA:7284.14" := ⟨sdSever.rule⟩
def priority : Article "CA:7284.15" :=
  ⟨direct (fun civilApplication : Bool => civilApplication)
    (fun _ => ("Exclusive Sacramento County venue","Preference in scheduling and hearing"))⟩
structure Surcharge where
  agencyOrItsElectorateLevyOrSupplyChainCharge : Bool
  item : Goods
  otherwiseSubjectAndNoDisputedClassification : Bool
  action : Date
  protectedTermsImposedExtendedOrIncreased : Date
  continuingOrReauthorizingSameTerms : Bool
  part15Or16 : Bool
  generallyApplicableBroadRange : Bool
  usesGroceryClassificationForHigherRate : Bool
  competentCourtFoundStatutoryConflictAndValidMunicipalPower : Bool
  cultivaGovernsPenalty : Bool
  deriving Repr, ToJson, FromJson
def preserved (x : Surcharge) := x.continuingOrReauthorizingSameTerms &&
  civilDay x.protectedTermsImposedExtendedOrIncreased ≤ civilDay ⟨2018,1,1⟩
def protectedMeasure (x : Surcharge) := preserved x || x.part15Or16 ||
  (x.generallyApplicableBroadRange && !x.usesGroceryClassificationForHigherRate)
def targeted (rev : Bool) (x : Surcharge) := activeOn x.action &&
  x.agencyOrItsElectorateLevyOrSupplyChainCharge && groceries rev x.item
def conflicts (rev : Bool) (x : Surcharge) := targeted rev x && !protectedMeasure x
structure Grocery where
  prohibitionOnFace : Bool
  findingsTriggerTextOfF : Bool
  administerTerminationUnderF : Option Bool
  deriving Repr, ToJson, DecidableEq
-- Cultiva La Salud v. State of California, C095486, pt. II.C.
-- Silence on local taxing power is deliberate. Check it independently.
def reportLevy (rev : Bool) (x : Surcharge) : Grocery :=
  let barred := conflicts rev x
  let findings := barred && x.competentCourtFoundStatutoryConflictAndValidMunicipalPower
  ⟨barred,findings,if x.cultivaGovernsPenalty || !findings then some false else none⟩
def restriction : Article "CA:7284.12" :=
  ⟨direct (fun p : Bool × Surcharge => p.2.otherwiseSubjectAndNoDisputedClassification)
     (fun p => reportLevy p.1 p.2)⟩
theorem cultiva (rev : Bool) (x : Surcharge) (h : x.cultivaGovernsPenalty) :
    (reportLevy rev x).administerTerminationUnderF = some false := by simp [reportLevy,h]
theorem outsideBan (rev : Bool) (x : Surcharge) (h : x.part15Or16) :
    (reportLevy rev x).prohibitionOnFace = false := by simp [reportLevy,conflicts,protectedMeasure,h]
def grocer (x : Surcharge) : Except String Grocery := do
  if !x.action.valid2025 || !x.otherwiseSubjectAndNoDisputedClassification ||
      !x.protectedTermsImposedExtendedOrIncreased.valid || !x.cultivaGovernsPenalty ||
      civilDay x.action < civilDay x.protectedTermsImposedExtendedOrIncreased ||
      groceries true x.item != groceries false x.item ||
      (x.competentCourtFoundStatutoryConflictAndValidMunicipalPower && !conflicts true x) then
    throw "Verify §7284.10 classification under both versions, timing, findings and governing precedent separately."
  return reportLevy true x
def softDrink (day : Nat) (ruling : Bool) : Surcharge :=
  ⟨true,⟨true,false,false⟩,true,⟨2025,11,1⟩,⟨2018,1,day⟩,true,false,false,true,ruling,true⟩
end TaxLaw.Levy
