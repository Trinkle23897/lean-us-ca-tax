import TaxLaw.EndowmentTax
namespace TaxLaw.Insurers
open Lean SourceReading

inductive Carrier where
  | privateInsurer | exchangeWithAttorneys | compensationFund | homeProtection | other
  deriving DecidableEq, Repr, ToJson, FromJson

def insurer (c : Carrier) := c != .other && c != .homeProtection
def generalTax (c : Carrier) (doesBusinessHere : Bool) :=
  doesBusinessHere && (insurer c || c == .homeProtection)

inductive Office where
  | equalization | insuranceCommissioner | stateController
  deriving DecidableEq, Repr, ToJson
def terms (v : Office) := direct (fun contextOtherwise : Bool => !contextOtherwise) (fun _ => v)
def defaultDefinitions : Article "CA:12001" :=
  ⟨direct (fun inPart : Bool × Bool => inPart.1) (fun p => !p.2)⟩
def insurerDefinition : Article "CA:12003" :=
  ⟨direct insurer (fun c => (true, c == .exchangeWithAttorneys))⟩
def taxesAssessedOrAssessable : Article "CA:12005" :=
  ⟨direct (fun under28AndPart : Bool => under28AndPart) (fun _ => "includes tax which may be assessed and levied")⟩
def boardDefinition : Article "CA:12006" := ⟨terms .equalization⟩
def commissionerDefinition : Article "CA:12007" := ⟨terms .insuranceCommissioner⟩
def controllerDefinition : Article "CA:12008" := ⟨terms .stateController⟩

structure Plan where
  carrier : Carrier
  dental14087 : Bool
  healthServicesContractArticle : String
  date : Nat
  healthPremiumAndCapitation : Nat
  planSubcontractForBeneficiaries : Nat
  deriving Repr, ToJson, FromJson

def recognized (p : Plan) := p.date ≥ 20120701 && !insurer p.carrier && !p.dental14087 &&
  ["7.2.7","7.2.8","7.2.81","7.2.82","7.2.9","7.2.91","8.1","8.7"].contains p.healthServicesContractArticle

def managedRevenue (p : Plan) := p.healthPremiumAndCapitation-p.planSubcontractForBeneficiaries
def coveredPlan (p : Plan) := recognized p && p.planSubcontractForBeneficiaries ≤ p.healthPremiumAndCapitation
def managedPlans : Article "CA:12009" := ⟨direct (fun _ => true) recognized⟩
def managedBasis : Article "CA:12240" := ⟨direct coveredPlan managedRevenue⟩
def capitation : Article "CA:12241" := ⟨direct coveredPlan managedRevenue⟩
def managedOperative : Article "CA:12242" :=
  ⟨direct (fun d : Nat => d ≥ 20120701) (fun _ => "article operative; a separate levy must govern")⟩

def lateCoverage (p : Plan) (service : Nat) :=
  coveredPlan p && 20090101 ≤ service && service ≤ 20130630 && service ≤ p.date && managedRevenue p > 0

structure Voyage where
  writtenHere : Bool
  coveredVoyageRiskWithOceanLeg : Bool
  marineBuilderOrWar : Bool
  includesUndocumentedHullOrAssociatedRisk : Bool
  customaryOceanForm : Bool
  boatBusinessRentCharterCommercialBuildOrRepair : Bool
  deriving Repr, ToJson, FromJson

def ocean (x : Voyage) :=
  x.writtenHere && (x.coveredVoyageRiskWithOceanLeg || x.marineBuilderOrWar) &&
    (!x.includesUndocumentedHullOrAssociatedRisk ||
      (x.customaryOceanForm && x.boatBusinessRentCharterCommercialBuildOrRepair))

def vessel (c : Carrier × Voyage) := insurer c.1 && ocean c.2
def oceanDefinition : Article "CA:12002" := ⟨direct (fun _ => true) ocean⟩
def seaDefinition : Article "CA:12004" := ⟨direct (fun _ => true) vessel⟩
def seaDefinitionsOnly : Article "CA:12071" :=
  ⟨direct ocean (fun _ => "apply the underwriting definitions")⟩
def insurerAnnual : Article "CA:12201" :=
  ⟨direct (fun p : Carrier × Bool × Nat => p.2.2 ≥ 20130701 && generalTax p.1 p.2.1)
    (fun _ => "annual tax with specified rates, bases and deductions")⟩

inductive LocalLevy where
  | realEstate | retaliatory | vehicleRegistrationOrStateVehicleTax | marine | otherClass
  | attorneyPrincipalIncome | attorneyOther | trustBusinessUnderBankingLaws | ordinary
  deriving DecidableEq, Repr, ToJson, FromJson

-- Read with California Constitution XIII §28(f)(2), (g).
def survives (isMarine : Bool) : LocalLevy → Bool
  | .ordinary | .attorneyPrincipalIncome => false
  | .otherClass => isMarine
  | .marine => !isMarine
  | .realEstate | .retaliatory | .vehicleRegistrationOrStateVehicleTax => true
  | .trustBusinessUnderBankingLaws | .attorneyOther => !isMarine

def displacedSea : Article "CA:12102" := ⟨direct (fun _ => true) (survives true)⟩
def displacedPremiums : Article "CA:12204" := ⟨direct (fun _ => true) (survives false)⟩

def notifyClient (lifeInsurerOrAgent quotesOnlyOneTaxInclusivePrice : Bool) :=
  lifeInsurerOrAgent && !quotesOnlyOneTaxInclusivePrice
def disclosure : Article "CA:12210" :=
  ⟨checked (fun p : Bool × Bool => p.1) Prod.snd (fun _ => true) (fun _ => false)
      (fun p => notifyClient p.1 p.2) (by intro p h; cases p; simp_all [notifyClient])⟩

theorem hull_exception (x : Voyage) (h : x.includesUndocumentedHullOrAssociatedRisk) :
    ocean x = true ↔ x.writtenHere = true ∧
      (x.coveredVoyageRiskWithOceanLeg = true ∨ x.marineBuilderOrWar = true) ∧
      x.customaryOceanForm = true ∧ x.boatBusinessRentCharterCommercialBuildOrRepair = true := by
  simp [ocean,h,and_assoc]

theorem removed_managed (p : Plan) (s : Nat)
    (h : insurer p.carrier || p.dental14087 || s > 20130630) : lateCoverage p s = false := by
  simp [lateCoverage,coveredPlan,recognized] at *; grind

end TaxLaw.Insurers
