import TaxLaw.ReadingEveryParagraph
import TaxLaw.CommercialFleetCredit
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
inductive RefuelMedium where
  | approvedGasOrAlcohol (namedVolume otherVolume : Nat)
  | biodieselBlend (biodiesel diesel kerosene : Nat)
  | electricity | transportation45Z | other
  deriving Repr,DecidableEq,ToJson,FromJson

def mixedTwo : RefuelMedium → Bool
  | .biodieselBlend bio diesel kerosene =>
     (bio>0 && (diesel>0 || kerosene>0)) || (diesel>0 && kerosene>0)
  | _ => false
def minimumBiodiesel : RefuelMedium → Bool
  | .biodieselBlend bio diesel _ => bio>0 && 5*bio ≥ bio+diesel
  | _ => false
-- Named gas/alcohol constituents are ethanol, natural gas (including
-- compressed and liquefied), liquefied petroleum gas and hydrogen.
def fuel30C (fuel : RefuelMedium) :=
   match fuel with
   | .approvedGasOrAlcohol n other => n>0 && 100*n ≥ 85*(n+other)
   | .biodieselBlend .. => mixedTwo fuel && minimumBiodiesel fuel
   | .electricity | .transportation45Z => true
   | .other => false

inductive ChargerOwner where
  | individualHome | depreciable
  | sellingToExempt (use50b3Or4 properAmountDisclosed leased exemptClaim6417 : Bool)
  | otherUse
  deriving Repr,ToJson,FromJson,DecidableEq

def eligibleSaleC : ChargerOwner → Bool
 | .sellingToExempt legal stated leased requested => legal && stated && !leased && !requested
 | _ => false

structure PowerWork where
  installationCostNetOfExcludedCosts : Nat
  expensed179 : Nat
  startOfConstruction : California.Date
  serviceEntry : California.Date
  storesOrDispensesAtPointOfUseOrCharges : Bool
  nonbuildingOriginalUse : Bool
  abroad50b1 : Bool
  tractLowIncome45De : Bool
  urbanMostRecentCensus : Bool
  medium : RefuelMedium
  canDischargeToExternalLoad : Bool
  publicRoadNotRail : Bool
  wheels : Nat
  electricDrive : Bool
  useInstructionsForMissingCitation : Bool
  owner : ChargerOwner
  projectIncludesThisItem : Bool
  paysPrevailingEveryContractor : Bool
  wageCures45b7BVerified : Bool
  apprentices45b8OrExceptions : Bool
  electOut : Bool
  ceasesQualifyingAfterCredit : Bool
  regularAfterSubpartAAnd27 : Nat
  tentativeMinimum : Nat
  deriving Repr,ToJson,FromJson

def shorterVehicle (x : PowerWork) := x.wheels == 2 || x.wheels == 3
def businessSite (x : PowerWork) := x.owner == .depreciable || eligibleSaleC x.owner
def bikeSite (x : PowerWork) :=
   businessSite x && shorterVehicle x && x.publicRoadNotRail && x.electricDrive && x.medium == .electricity
def tractPermits (x : PowerWork) := x.tractLowIncome45De || !x.urbanMostRecentCensus
def laborFactor (x : PowerWork) :=
   (x.paysPrevailingEveryContractor || x.wageCures45b7BVerified) && x.apprentices45b8OrExceptions

def eligibleWork (x : PowerWork) :=
   x.storesOrDispensesAtPointOfUseOrCharges && x.nonbuildingOriginalUse && !x.abroad50b1 &&
    tractPermits x && x.publicRoadNotRail && (x.wheels ≥ 4 || bikeSite x) &&
    fuel30C x.medium && (x.medium  !=  .electricity || x.electricDrive)

def plugFacts (x : PowerWork) : Marketplace.Plug :=
   ⟨x.serviceEntry,x.startOfConstruction,eligibleWork x,businessSite x,x.owner == .individualHome,
      x.electOut,laborFactor x,x.installationCostNetOfExcludedCosts,x.expensed179⟩

-- §30C(f)(1)(A) references an absent paragraph. Report the issue and
-- compute under the explicitly selected Form 8911 interpretation.
def infrastructureCredit (x : PowerWork) : Option Marketplace.Charging :=
  if !x.startOfConstruction.valid || !x.serviceEntry.valid || x.startOfConstruction.stamp>x.serviceEntry.stamp ||
     x.expensed179>x.installationCostNetOfExcludedCosts || !x.projectIncludesThisItem ||
     (bikeSite x && !x.useInstructionsForMissingCitation) then none
  else some (Marketplace.charged ⟨[plugFacts x],x.regularAfterSubpartAAnd27,x.tentativeMinimum,true⟩)

def chargeVan (pays : Bool) : PowerWork :=
  ⟨320000,20000,⟨2024,10,1⟩,⟨2025,12,10⟩,true,true,false,false,false,
    .electricity,true,true,4,true,false,.depreciable,true,pays,false,true,false,false,2000,1500⟩

theorem reverse_flow_permitted (x : PowerWork) (outward : Bool) :
    infrastructureCredit {x with canDischargeToExternalLoad:=outward} = infrastructureCredit x := rfl
theorem without_kerosene (k : Nat) :
    fuel30C (.biodieselBlend 20 80 k) ∧ ¬fuel30C (.biodieselBlend 19 81 k) := by
   simp [fuel30C,mixedTwo,minimumBiodiesel]
theorem prevailing_rate :
  (infrastructureCredit (chargeVan false)).map (·.business38)=some 18000 ∧
  (infrastructureCredit (chargeVan true)).map (·.business38)=some 90000 ∧
  (infrastructureCredit {chargeVan true with owner:=.individualHome,expensed179:=0}).map
      (fun z => (z.personalAvailable,z.personalUsed))=some (1000,500) := by decide +kernel
end TaxLaw.HouseholdCreditsLaw
