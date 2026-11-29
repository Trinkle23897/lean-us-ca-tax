import TaxLaw.ConvertedFarm
import TaxLaw.FireReconciliation
import TaxLaw.WhereGainsCount
namespace TaxLaw.ReplacementLaw
open Lean
open Disposition (Weather Reason Substitute)
open California (Date)
deriving instance Repr,ToJson,FromJson for Weather,Reason,Substitute

-- §1033(c)–(f), (j). A deeming rule supplies the event,
-- not a completed reinvestment or a tax election.
inductive Government where | federal | state | local | tribal | other
 deriving DecidableEq,Repr,ToJson,FromJson
inductive Program where
 | acreage (withinProject conformityDisposition : Bool)
 | disease (livestock destroyedOrDisposedByDisease : Bool)
 | hazard (transferee : Government) (actsAtEnactmentTransfer : Bool)
 | microwave (sold : Date) (fccCertifiedPCSreallocation1850to1990MHz : Bool)
 deriving Repr,ToJson,FromJson
def supported (ca : Bool) : Program → Bool
 | .hazard ..=> !ca
 | .microwave d _=> !ca && d.valid
 | _=>true
def voluntary (ca : Bool) (x : Program) :=
 if supported ca x then some (match x with
 | .acreage g w | .disease g w=>g && w
 | .hazard toGov acts=> toGov != Government.other && acts
 | .microwave d cert=> d.stamp>19950314 && d.stamp<20000101 && cert) else none
def Deemed : Program → Prop
 | .acreage g w | .disease g w=>g ∧ w
 | .hazard toGov acts=> (toGov=.tribal ∨ toGov=.federal ∨ toGov=.state ∨ toGov=.local) ∧ acts
 | .microwave d cert=>19950314<d.stamp ∧ d.stamp<20000101 ∧ cert
theorem when_compulsory (ca : Bool) (x : Program) (v : Bool) :
 voluntary ca x=some v ↔ supported ca x ∧ (v=true ↔ Deemed x) := by
 cases x with
 | hazard g _=>cases g <;>simp [voluntary,Deemed] <;>grind
 | acreage _ _ | microwave _ _ | disease _ _=>simp [voluntary,Deemed];grind
def signOfCase (ca : Bool) (tag : Nat) (p : Program) :=
 let place := match p with | .acreage ..=>1 | .disease ..=>2 | _=>3
 if tag=place || tag=0 then voluntary ca p else none
theorem only_this_event (ca : Bool) (tag : Nat) (p : Program) (v : Bool) :
 signOfCase ca tag p=some v ↔
    (tag=0 ∨ match p with | .acreage ..=>tag=1 | .disease ..=>tag=2 | _=>tag=3) ∧
    supported ca p ∧ (v=true ↔ Deemed p) := by
 cases p <;> simp [signOfCase,when_compulsory] <;>grind [when_compulsory]
def countAnimals (p : Weather) :=
 if Disposition.animalCount p>0 then some (Disposition.weatherTerms p) else none
theorem applied_to_excess (p : Weather) (v : Option (Nat × Nat × Bool)) :
 some (countAnimals p)=some v ↔
 (v.isSome ↔ p.solelyWeather ∧ p.draftBreedingOrDairyNotPoultry ∧ p.normalNumber<p.sold) ∧
 ∀ n y b,v=some (n,y,b) →
    n+p.normalNumber=p.sold ∧ y=(if p.federalAssistance then 4 else 2) ∧
    (b=true ↔ p.federalAssistance ∧ p.continuesBeyondThree) := by
 cases v with
 | none=>simp [countAnimals,Disposition.animalCount];grind
 | some z=>rcases z with ⟨n,m,k⟩;simp [countAnimals,Disposition.weatherTerms,Disposition.animalCount];grind
def changeLivestock (s : Substitute) := Disposition.specialFarmUse s
theorem substitute_for_herd (s : Substitute) (v : Bool) :
 some (changeLivestock s)=some v ↔
   (v=true ↔ s.farming ∧ s.nonFeasibleLivestock ∧ (s.weather ∨ s.soilOrOtherContamination) ∧
    (s.real → s.soilOrOtherContamination)) := by
 simp [changeLivestock,Disposition.specialFarmUse];grind
def dryWeather := Rebuilding.storm (Rebuilding.cattle false)
def dryLand := Rebuilding.changeUse (Rebuilding.cattle false)
end TaxLaw.ReplacementLaw
