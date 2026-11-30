import TaxLaw.ReadingEveryParagraph
import TaxLaw.CleanEnergyCosts
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
inductive CleanCreditAnswer where
 | amount (usd : Nat)
 | fraction (numeratorDenominator : Nat × Nat)
 | spending (limits : PersonalCredit.EnergyUse)
 | dated (day : California.Date)
 | needsReview | allocateCreditByProperty
 | basisReduction (usd : Nat)
 | percent (rate : Nat)
 | meets (value : Bool)
 | guidance (rule : String)
 deriving Repr,ToJson,DecidableEq

inductive Residential where
 | cleanProperty (unit : CleanUnit)
 deriving Repr,ToJson,FromJson

def residential : Residential → Plan CleanCreditAnswer
 | .cleanProperty x =>
   let k := x.property.index
   let valid := cleanRecord x
   let residence := x.dwellingUSResidential
   let sun := match x.property with | .solarWater pct _ => pct | _ => 0
   let certified : Bool := match x.property with | .solarWater _ ok => ok | _ => false
   let ground := match x.property with | .geothermal g _ => g | _ => false
   let standard := match x.property with | .geothermal _ ok => ok | _ => false
   let battery := match x.property with | .storage wh => wh | _ => 0
   let date := spentOn x
   let year := x.placedInService.year
   let active := installedD x && date.year == 2025
   let joint : Bool := active && k == 3 && x.othersFuelCostsSameHome.isSome
   let total := x.costs.share.1+x.costs.share.2*x.othersFuelCostsSameHome.getD 0
   let coop : Bool := match x.costs.interest with | .cooperative .. => true | _ => false
   let condo : Bool := match x.costs.interest with | .condominium .. => true | _ => false
   let association : Bool := match x.costs.interest with | .condominium _ m r .. => m && r | _ => false
   ⟨"US:25D",[
    [clause valid False (.amount (projectD x)),
     clause (¬valid) False .needsReview],
    [clause (active ∧ k=1) False (.amount (projectD x))],
    [clause (active ∧ k=2) False (.amount (projectD x))],
    [clause (active ∧ k=3) False (.amount (projectD x))],
    [clause (active ∧ k=4) False (.amount (projectD x))],
    [clause (active ∧ k=5) False (.amount (projectD x))],
    [clause (active ∧ k=6) False (.amount (projectD x))],
    [clause valid False (.dated date)],
    [clause (active ∧ k=3) False (.amount x.property.watts)],
    [clause (k=2 ∧ ¬certified) False (.amount 0)],
    [clause valid False (.spending (currentOrCarry x))],
    [clause valid False (.meets (installedD x))],
    [clause (k=2) False (.meets (residence && sun≥5000 && sun≤10000))],
    [clause (k=1) False (.meets (residence))],
    [clause (k=3) False (.meets (installedD x))],
    [clause (k=4) False (.meets (residence))],
    [clause (k=5) False (.meets (residence && ground && standard))],
    [clause (k=5) False (.meets (ground && standard))],
    [clause (k=5) False (.meets (ground))],
    [clause (k=5) False (.meets (standard))],
    [clause (k=6) False (.meets (residence && battery≥3000))],
    [clause (k=6) False (.meets (residence))],
    [clause (k=6) False (.meets (battery≥3000))],
    [clause valid False (.fraction x.costs.share)],
    [clause valid False (.amount (x.costs.onsiteOriginal+x.costs.connections))],
    [clause (x.incorporatedIntoRoof ∧ (k=2 ∨ k=1)) False (.guidance "Structural use alone cannot disqualify solar water or electric roof equipment.")],
    [clause valid False (.amount x.costs.poolHotTubOrOtherFunction)],
    [clause (k=3) False (.meets (joint))],
    [clause joint False (.fraction (1667*x.property.watts,500))],
    [clause joint False (.fraction (allocatedCostD x))],
    [clause joint False (.fraction x.costs.share)],
    [clause (joint ∧ total>0) False (.fraction (1667*x.property.watts*x.costs.share.1,500*total))],
    [clause joint False (.fraction x.costs.share)],
    [clause joint False (.fraction (total,x.costs.share.2))],
    [clause (valid ∧ coop) False (.fraction x.costs.interest.ratio)],
    [clause (valid ∧ condo) False (.fraction x.costs.interest.ratio)],
    [clause condo False (.meets (association))],
    [clause (valid ∧ x.costs.nonbusinessBps<8000) False (.fraction x.costs.share)],
    [clause valid x.newStructureFirstUse.isSome (.dated x.originalInstallationDone)],
    [clause (valid ∧ x.newStructureFirstUse.isSome) False (.dated date)],
    [clause (valid ∧ projectD x>0) (x.carryFrom2024>0) (.basisReduction (currentOrCarry x).residentialAllowed),
     clause (valid ∧ projectD x>0 ∧ x.carryFrom2024>0) False .allocateCreditByProperty],
    [clause (valid ∧ year≥2017) False (.percent (cleanRate year))],
    [clause (valid ∧ year≥2017 ∧ year<2020) False (.percent 30)],
    [clause (valid ∧ year≥2020 ∧ year≤2021) False (.percent 26)],
    [clause (valid ∧ year≥2022) False (.percent 30)],
    [clause (valid ∧ date.year>2025) False (.amount 0)]]⟩

def batteryTest (wh : Nat) (residentialBps : Nat) : CleanUnit :=
  let s := fuelOccupant true
  {s with property := .storage wh, othersFuelCostsSameHome:=none,
          costs := {s.costs with nonbusinessBps := residentialBps}}

theorem battery_and_business_use :
    projectD (batteryTest 2999 8000)=0 ∧
    projectD (batteryTest 3000 7999)=2880 ∧
    projectD (batteryTest 3000 8000)=3600 := by decide +kernel


abbrev ResidentialOutcome := Judgments CleanCreditAnswer
abbrev cleanSystemRule := readPlan residential

theorem cleanSystem_cases (k : String) (x : Residential) (v : ResidentialOutcome) :
    resolve (cleanSystemRule k) x=some v ↔ permits (cleanSystemRule k) x v :=
  prescribed_effect (cleanSystemRule k) x v
end TaxLaw.HouseholdCreditsLaw
