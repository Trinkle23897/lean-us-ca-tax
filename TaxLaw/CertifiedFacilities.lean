import TaxLaw.LossOfBusinessUse
import TaxLaw.Stewardship
namespace TaxLaw.ExpenseLaw
open Lean
open California (Date)

inductive Regulator where
  | airResourcesBoard | waterResourcesControlBoard | otherStateAgency
  deriving DecidableEq, Repr, ToJson, FromJson

/-- IRC §169(d). Partial certifications use the certified
    cost only, excluding costs expected to be recovered from
    operation. A building must serve treatment exclusively. -/
structure Treatment where
 controlsAirRatherThanWater : Bool
 inCalifornia : Bool
 stateCertificate : Option Regulator
 stateAgencyHasJurisdiction : Bool
 federalApproval : Bool
 identifiableTangibleDepreciableTreatment : Bool
 mixedBuildingOrComponents : Bool
 significantlyChangesOutputLifeCostOrProcess : Bool
 plantOperationYear : Nat
 coalFired : Bool
 facilityInService : Date
 finishedOrAcquired : Date
 builtOrAcquiredWithNewUse : Bool
 properElection : Bool
 eligibleCostExcludingAdditions : Nat
 initialUsefulMonths : Nat
 deriving Repr, ToJson, FromJson

def localBoard (s : Treatment) :=
    if s.controlsAirRatherThanWater then Regulator.airResourcesBoard else .waterResourcesControlBoard

def qualifyingCertificate (ca : Bool) (s : Treatment) :=
  s.stateCertificate.isSome && s.stateAgencyHasJurisdiction && s.federalApproval &&
    (!ca || (s.inCalifornia && s.stateCertificate==some (localBoard s)))

def dates169 (s : Treatment) :=
  s.initialUsefulMonths>0 && s.plantOperationYear>0 && s.facilityInService.valid &&
  s.finishedOrAcquired.valid && s.finishedOrAcquired.stamp≤s.facilityInService.stamp &&
  s.finishedOrAcquired.stamp>(if s.plantOperationYear<1976 then 19681231 else 20050411)

/-- Operating property was originally in operation before
    1976, or an atmospheric control for a primarily coal-fired
    plant. In the second case the construction basis cutoff is
    April 11, 2005. Measure useful life at the first month. -/
def Treatment.control (s : Treatment) : Improvement.Control :=
  ⟨s.properElection,s.inCalifornia,s.plantOperationYear,
    s.controlsAirRatherThanWater && s.coalFired && s.facilityInService.stamp>20050411,
    Research.recognized s.eligibleCostExcludingAdditions s.initialUsefulMonths 180,0⟩

def pollution (ca : Bool) (s : Treatment) :=
 if dates169 s && qualifyingCertificate ca s && s.properElection &&
    s.identifiableTangibleDepreciableTreatment && !s.mixedBuildingOrComponents &&
    s.builtOrAcquiredWithNewUse && !s.significantlyChangesOutputLifeCostOrProcess &&
    Improvement.term s.control>0 then
  some (Improvement.term s.control,s.control.netAmortizableBasis)
 else none

def IsCertified (ca : Bool) (s : Treatment) :=
   s.stateAgencyHasJurisdiction ∧ s.federalApproval ∧ s.stateCertificate≠none ∧
     (ca → s.inCalifornia ∧ s.stateCertificate=some (localBoard s))

def Term169 (s : Treatment) (n : Nat) :=
  (s.plantOperationYear<1976 ∧ n=60) ∨
  (s.plantOperationYear≥1976 ∧ s.controlsAirRatherThanWater ∧ s.coalFired ∧
    s.facilityInService.stamp>20050411 ∧ n=84)

theorem special_coal_term (s : Treatment) (v : Nat) :
   (Improvement.term s.control>0 ∧ Improvement.term s.control=v) ↔ Term169 s v := by
  simp [Improvement.term,Treatment.control,Term169];grind

theorem approved_cost_and_term (ca : Bool) (s : Treatment) (p : Nat × Nat) :
   pollution ca s=some p ↔ dates169 s ∧ IsCertified ca s ∧ s.properElection ∧
     s.builtOrAcquiredWithNewUse ∧ s.identifiableTangibleDepreciableTreatment ∧
     ¬s.mixedBuildingOrComponents ∧ ¬s.significantlyChangesOutputLifeCostOrProcess ∧
     Term169 s p.1 ∧ p.2=Research.recognized s.eligibleCostExcludingAdditions s.initialUsefulMonths 180 := by
  have cert : qualifyingCertificate ca s ↔ IsCertified ca s := by
     cases ca <;> cases h : s.stateCertificate <;> simp [qualifyingCertificate,IsCertified,h] <;> grind
  obtain ⟨n,b⟩ := p
  simp [pollution,cert,←special_coal_term]
  unfold Treatment.control;grind

def plantIn (ca : Bool) : Treatment :=
  ⟨true,ca,if ca then some .airResourcesBoard else some .otherStateAgency,true,true,
   true,false,false,1988,true,⟨2025,4,12⟩,⟨2025,4,12⟩,true,true,84000,360⟩

theorem certified_elsewhere :
    pollution false (plantIn false)=some (84,42000) ∧ pollution true (plantIn false)=none ∧
    pollution true {plantIn true with plantOperationYear:=1975}=some (60,42000) := by decide +kernel
end TaxLaw.ExpenseLaw
