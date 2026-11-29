import TaxLaw.IssuerFailures
namespace TaxLaw.Preparers
open SourceReading Procedure Merchants Lean
def fuelDollars (tampered : Bool) (priorByRelated gallons : Nat) :=
  max (if tampered then 25000 else 1000*(priorByRelated+1)) (10*gallons)
def wrongDye : Article "US:6715" :=
  ⟨direct (fun q : Bool × Nat × Nat => q.1)
    (fun (_actionWithKnowledgeAsRequired,priorByRelated,gallons) => fuelDollars false priorByRelated gallons)⟩
structure Security where
  unitTampered : List Nat
  missingStandards : Nat
  uncorrectedDaysAfterActualOrConstructiveKnowledge : Nat
  culpableParticipants : Bool
  affiliatedParent : Bool
def security : Article "US:6715A" :=
  ⟨onFacts (fun x : Security =>
    ((x.unitTampered.map (fuelDollars true 0)).sum +
     1000*(x.missingStandards+x.uncorrectedDaysAfterActualOrConstructiveKnowledge),
     x.culpableParticipants,x.affiliatedParent))⟩
def inspection : Article "US:6717" := ⟨countCharge false 1000⟩
def display : Article "US:6718" :=
  ⟨onFacts (fun unexcusedFailuresByVesselMonth : List Nat =>
     500*(unexcusedFailuresByVesselMonth.filter (· > 0)).length)⟩
def licenses : Article "US:6719" :=
  ⟨onFacts (fun continuingDaysAfterEachUnexcusedInitial : List Nat =>
    10000*continuingDaysAfterEachUnexcusedInitial.length+1000*continuingDaysAfterEachUnexcusedInitial.sum)⟩
def unsuitable : Article "US:6720A" :=
  ⟨direct (fun p : Bool × Nat => p.1) (fun (_knowingCoveredSales,acts) => 10000*acts)⟩
def vessel : Article "US:6725" := ⟨countCharge false 10000⟩
theorem fuel_base (p gallons : Nat) : 1000*(p+1) ≤ fuelDollars false p gallons := by
  unfold fuelDollars; exact Nat.le_max_left ..
end TaxLaw.Preparers
