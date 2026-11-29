import TaxLaw.BreweryTransfer
namespace TaxLaw.AlcoholLaw
open SourceReading Procedure Merchants Lean
open DrinkTaxes
structure Vinegar where
  prescribedProcessAndConditions : Bool
  exclusiveAuthorizedUseOnPremises : Bool
  formedAlcoholBps : Nat
  removed : Bool
  proofSpiritsProportionBps : Nat
def specialPlant (x : Vinegar) :=
 x.prescribedProcessAndConditions && x.exclusiveAuthorizedUseOnPremises && x.formedAlcoholBps≤1500
def improperRemoval (x : Vinegar) := x.removed && x.proofSpiritsProportionBps>200
structure Fruit where
  statutoryCategory : Bool
  unavoidableOnly : Bool
  alcoholBps : Nat
  unfitBeforeRemoval : Bool
  bondedNaturalWineUse : Bool
  prescribedConditionsMet : Bool
def within (x : Fruit) := x.statutoryCategory && x.unavoidableOnly &&
  (x.unfitBeforeRemoval || (x.alcoholBps≤2400 && x.bondedNaturalWineUse)) && x.prescribedConditionsMet
inductive Reason where
  | supervisoryPilot | nationalDefense | disaster
  deriving DecidableEq
inductive Duty where
  | taxPayment | bond | regulatory | other
  deriving DecidableEq
def waivable (r : Reason) (d : Duty) (temporaryAndFindingsMade : Bool) :=
 temporaryAndFindingsMade && d != Duty.taxPayment && (r != Reason.supervisoryPilot || d==.regulatory)
theorem payment_stands (r : Reason) (c : Bool) : waivable r .taxPayment c=false := by simp [waivable]
def limits (r : Reason) := onFacts (fun q : Duty × Bool => waivable r q.1 q.2)
def establish : Article "US:5501" :=
  ⟨onFacts specialPlant⟩
def beforeStart : Article "US:5502" :=
  ⟨direct (fun p : Bool × Bool => p.1 && p.2)
    (fun (_coveredVinegarBusiness,_commencing) => "Registration, prior permission and compliance required.")⟩
def regulated : Article "US:5503" :=
  ⟨expected "Covered plant construction and equipment must comply with regulations."⟩
def prohibitedRemoval : Article "US:5504" :=
  ⟨onFacts improperRemoval⟩
def restoredTax : Article "US:5505" :=
  ⟨direct (fun p : Vinegar => !specialPlant p || improperRemoval p) (fun _ => "Apply subchapter A tax on offending spirits.")⟩
def concentrate : Article "US:5511" :=
  ⟨direct within (fun _ => "Chapter inapplicable except 5178(a)(2)(C), 5179, 5203(b)-(d), 5552.")⟩
def subjectAfter : Article "US:5512" :=
  ⟨direct (fun p : Bool × Nat × Bool => p.1 && p.2.1≥50 && p.2.2)
    (fun (_originallyFree5511,_affectedProductOrSourceBps,_unlawfulSaleTransportOrUse) =>
      "Apply 5001(a)(6). Person responsible liable for tax.")⟩
def protection : Article "US:5552" :=
  ⟨expected "Secretary may require necessary revenue safeguards at designated premises."⟩
def official : Article "US:5553" :=
  ⟨expected "Secretary may assign revenue officers as necessary."⟩
def pilotRelief : Article "US:5554" :=
  ⟨limits .supervisoryPilot⟩
def reportActs : Article "US:5555" :=
  ⟨expected "Persons liable for tax or collection must maintain prescribed records and returns."⟩
def differing : Article "US:5556" :=
  ⟨expected "Secretary may distinguish regulatory requirements for differing materials and systems."⟩
def investigate : Article "US:5557" :=
  ⟨onFacts (fun warrantsProsecution : Bool => ("Investigate violation. Report to district US Attorney if warranted.", warrantsProsecution))⟩
def officers : Article "US:5558" :=
  ⟨Examination.authorizedService.rule⟩
def quantities : Article "US:5559" :=
  ⟨expected "Authorized quantities may be verified by count, measurement, weight, statistics or other prescribed means."⟩
def cumulative : Article "US:5560" :=
  ⟨restriction "Applicable consistent Subtitle F provisions extend to this subtitle."⟩
def defense : Article "US:5561" :=
  ⟨limits .nationalDefense⟩
def catastrophe : Article "US:5562" :=
  ⟨limits .disaster⟩
end TaxLaw.AlcoholLaw
