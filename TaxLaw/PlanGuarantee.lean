import TaxLaw.StateAdditions
namespace TaxLaw.Additions
open SourceReading Procedure Merchants Lean
structure Compliance where
  anyMissedReturn : Bool
  priorUnpaidWhenDue : Bool
  enteredAgreement : Bool
  defaultedOnAgreement : Bool
  deriving Repr,ToJson,FromJson
structure Proposed where
  incomeTaxIndividual : Bool
  excludingIncidentals : Nat
  preceding5TaxYearsBothIfJoint : Compliance
  financialInabilityAgencyFinding : Option Bool
  requiredInformationSubmitted : Bool
  payAllWithinMonths : Nat
  agreeFutureCompliance : Bool
  deriving Repr,ToJson,FromJson
def clean (us : Bool) (p : Compliance) :=
  !p.anyMissedReturn && if us then !p.priorUnpaidWhenDue && !p.enteredAgreement else !p.defaultedOnAgreement
def threshold (us : Bool) (x : Proposed) :=
  x.incomeTaxIndividual && x.agreeFutureCompliance &&
   x.excludingIncidentals ≤ (if us then 10000 else 25000) && x.requiredInformationSubmitted &&
   x.payAllWithinMonths ≤ (if us then 36 else 60) && clean us x.preceding5TaxYearsBothIfJoint
def mustAccept (us : Bool) (x : Proposed) :=
  if threshold us x then x.financialInabilityAgencyFinding else some false
def guaranteed : Article "US:6159" := ⟨onFacts (mustAccept true)⟩
def stateGuaranteed : Article "CA:19008" := ⟨onFacts (mustAccept false)⟩
theorem unknown_finding (us : Bool) (x : Proposed) (g : threshold us x)
    (u : x.financialInabilityAgencyFinding = none) : mustAccept us x = none := by simp [mustAccept,g,u]
theorem used_before (p : Compliance) (used : p.enteredAgreement) (ok : p.anyMissedReturn = false)
    (noDefault : p.defaultedOnAgreement = false) : clean true p = false ∧ clean false p = true := by
  simp [clean,used,ok,noDefault]
structure ChoosePlan where
  us : Proposed
  ftb : Proposed
  deriving Repr,ToJson,FromJson
structure Promise where
  usRequiredToAcceptHere : Option Bool
  ftbRequiredToAcceptHere : Option Bool
  deriving Repr,DecidableEq,ToJson
def proposal (q : ChoosePlan) : Except String Promise := do
  if [q.us,q.ftb].any (fun x => x.payAllWithinMonths == 0 || x.excludingIncidentals == 0) then
    throw "Provide positive individual tax liability and term. Discretionary further agreements are separate."
  return ⟨mustAccept true q.us, mustAccept false q.ftb⟩
def proposalSame (n term : Nat) (entered : Bool) (finding : Option Bool) : ChoosePlan :=
  let x := Proposed.mk true n ⟨false,false,entered,false⟩ finding true term true
  ⟨x,x⟩
end TaxLaw.Additions
