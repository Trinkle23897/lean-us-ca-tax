import TaxLaw.AppraisalWindow
namespace TaxLaw.Parcel
open SourceReading Procedure Merchants Lean
def context : Article "CA:101" :=
  ⟨onFacts (fun displacedByContext : Bool => !displacedByContext)⟩
def doubleTax : Article "CA:102" :=
  ⟨onFacts (fun _ : Unit => "Division supplies no authority for double taxation")⟩
inductive Object where
  | landRight | mineMineralQuarryStandingTimberOrIncident
  | buildingStructureFixtureFenceOnLand
  /-- A perennial tree or vine still growing on the land. Use other for a detached plant. -/
  | fruitNutOrnamentalTreeOrVine (natural exempt : Bool) (datePalmAge : Option Nat)
  | other
  deriving Repr, DecidableEq
structure Asset where
  privateOwnershipPossible : Bool
  category : Object
  hypothetical83_5Solar : Bool
def improved : Object → Bool
  | .buildingStructureFixtureFenceOnLand => true
  | .fruitNutOrnamentalTreeOrVine natural exempt palm => !natural && !exempt && !(palm.any (· < 8))
  | _ => false
/-- Under BOE Rules 121 and 131(f), rooted perennials excluded from
    improvements (including a taxable date palm under eight) are land.
    Rule 131(g) separately governs the roll column for exempt plants. -/
def real (q : Asset) :=
  q.privateOwnershipPossible && q.category != .other
def active88 (otherRequirements : Bool) := decide (8213054 > 8885569) && otherRequirements
def property : Article "CA:103" := ⟨onFacts Asset.privateOwnershipPossible⟩
def land : Article "CA:104" := ⟨onFacts real⟩
def structureAssets : Article "CA:105" :=
  ⟨direct (fun x : Bool × Asset => !active88 x.1) (fun x => x.2.privateOwnershipPossible && improved x.2.category)⟩
def alternateAssets : Article "CA:105" :=
  ⟨direct (fun x : Bool × Asset => active88 x.1)
     (fun x => x.2.privateOwnershipPossible && improved x.2.category && !x.2.hypothetical83_5Solar)⟩
def personalGoods : Article "CA:106" :=
  ⟨direct (fun x : Bool × Asset => !active88 x.1) (fun x => x.2.privateOwnershipPossible && !real x.2)⟩
def alternateGoods : Article "CA:106" :=
  ⟨direct (fun x : Bool × Asset => active88 x.1)
    (fun x => x.2.privateOwnershipPossible && (!real x.2 || x.2.hypothetical83_5Solar))⟩
theorem dormant (conditions : Bool) : active88 conditions = false := by simp [active88]
def authorityRoll : Article "CA:108" :=
  ⟨onFacts (fun boardRequiredUnderConstitutionOrLaw : Bool => boardRequiredUnderConstitutionOrLaw)⟩
def separation : Article "CA:109" :=
  ⟨onFacts (fun stateOrAdequateRealLien : Bool × Bool =>
     if stateOrAdequateRealLien.1 || stateOrAdequateRealLien.2 then "Secured" else "Unsecured")⟩
def machine : Article "CA:109.5" :=
  ⟨direct (fun mechanicallyPreparedByAssessor : Bool => mechanicallyPreparedByAssessor)
    (fun _ => "Readily available legible display. Tax extensions may be omitted.")⟩
def electronic : Article "CA:109.6" :=
  ⟨onFacts (fun auditorCollectorSupervisorsCompleteAndAccessible : Bool × Bool × Bool × Bool =>
    let (a,b,c,e) := auditorCollectorSupervisorsCompleteAndAccessible
    a && b && c && e)⟩
def lawfulStandard : Article "CA:110.5" :=
  ⟨onFacts (fun ordinaryAndPrescribed : Nat × Option Nat => ordinaryAndPrescribed.2.getD ordinaryAndPrescribed.1)⟩
def anyInterest : Article "CA:115" := ⟨onFacts (fun legalEquitable : Bool × Bool => legalEquitable.1 || legalEquitable.2)⟩
def plat : Article "CA:116" := ⟨direct (fun plat : Bool => plat) (fun _ => "Map included")⟩
def taxLien : Article "CA:117" := ⟨onFacts (fun whenFiscalTaxBecomesLien : Date => whenFiscalTaxBecomesLien)⟩
def yearBetween (first last d : Date) := first.stamp ≤ d.stamp && d.stamp < last.stamp
def yearLimits : Article "CA:118" := ⟨onFacts (fun dates : Date × Date × Date => yearBetween dates.1 dates.2.1 dates.2.2)⟩
def sitting : Article "CA:119" :=
  ⟨direct (fun supervisorsAsEqualizers : Bool => supervisorsAsEqualizers) (fun _ => "County board")⟩
def taxAgency : Article "CA:121" :=
  ⟨onFacts (fun stateCountyCityAssessingLevyingDistrict : Bool × Bool × Bool =>
     stateCountyCityAssessingLevyingDistrict.1 || (stateCountyCityAssessingLevyingDistrict.2.1 && stateCountyCityAssessingLevyingDistrict.2.2))⟩
def revenueDistrict : Article "CA:122" :=
  ⟨direct (fun cityOrDistrictWithCountyAssessmentAndCollection : Bool => cityOrDistrictWithCountyAssessmentAndCollection)
    (fun _ => "Revenue district included")⟩
def assessor : Article "CA:128" := ⟨onFacts (fun countyAssessingOfficerAnyTitle : Bool => countyAssessingOfficerAnyTitle)⟩
def insufficient : Article "CA:134" :=
  ⟨onFacts (fun adequateLandAndPublicTransfer5081 : Bool × Bool =>
    !adequateLandAndPublicTransfer5081.1 || adequateLandAndPublicTransfer5081.2)⟩
def ratio (fiscalStartYear : Nat) := if fiscalStartYear ≤ 1980 then 25 else 100
def assessmentRatio : Article "CA:135" :=
  ⟨onFacts (fun yearCash : Nat × Nat => (yearCash.2*ratio yearCash.1,100,if yearCash.1 ≤ 1980 then 4 else 1))⟩
def rollEntries : Article "CA:136" :=
  ⟨direct (fun taxAssessmentEntered : Bool => taxAssessmentEntered) (fun _ => "Division applies notwithstanding contrary law")⟩
end TaxLaw.Parcel
