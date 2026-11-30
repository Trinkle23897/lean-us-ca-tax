import TaxLaw.ServiceAndRemainingDays
namespace TaxLaw.CodeConstructionLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)
open Returns (DisasterAreaStatus)
deriving instance Repr, ToJson, FromJson, DecidableEq for DisasterAreaStatus

inductive StateEvent where
 | naturalCatastrophe | fire | flood | explosion | other
 deriving Repr, DecidableEq, ToJson, FromJson

structure StateRequest where
  inStateDCorListedPossession : Bool
  kind : StateEvent
  governorOrDCMayorFoundSufficientMagnitude : Bool
  governorOrDCMayorRequestedInWriting : Bool
  consultedFEMAAdministrator : Bool
  secretaryAdopted : Bool
  deriving Repr, ToJson, FromJson

def qualifiedStateEvent (s : StateRequest) :=
  s.inStateDCorListedPossession && s.kind != .other && s.governorOrDCMayorFoundSufficientMagnitude

def canAcceptStateRequest (day : Date) (s : StateRequest) :=
   day.stamp>20250724 && qualifiedStateEvent s && s.governorOrDCMayorRequestedInWriting &&
    s.consultedFEMAAdministrator

inductive BenefitAction where
 | qualifyingContribution219or404 | distribution408d4 | recharacterization408Ad6
 | rollover402or403or408 | other | none
 deriving Repr, DecidableEq, ToJson, FromJson

structure FederalEvent where
  earliestIncident : Date
  declared : Date
  federal165i5A : Bool
  majorDisasterAndStafford408 : Bool
  fireWithStafford420 : Bool
  militaryOrTerror692c2 : Bool
  state : StateRequest
  secretaryFoundAffectedTaxpayer : Bool
  person : DisasterAreaStatus
  act : Act7508
  affectedEmployeePlanOrRelatedPerson : Bool
  planAction : BenefitAction
  discretionaryPeriod : Option (Date × Date)
  timelyReturnAfterRelief : Bool
  sameAreaDeclarations : List Date
  refundClaim : Option Date
  deriving Repr, ToJson, FromJson

def authorizedEvent (q : FederalEvent) :=
  q.federal165i5A || q.fireWithStafford420 || q.militaryOrTerror692c2 ||
    (canAcceptStateRequest q.declared q.state && q.state.secretaryAdopted)

def eligiblePlanStep (q : FederalEvent) :=
   q.affectedEmployeePlanOrRelatedPerson && q.planAction != .none && q.planAction != .other

def discretionaryDates (q : FederalEvent) :=
  q.discretionaryPeriod.filter (fun (a,b) =>
    a.valid && b.valid && a.stamp≤b.stamp && b.stamp < (Procedure.months a 12).stamp &&
      authorizedEvent q && (q.secretaryFoundAffectedTaxpayer || q.affectedEmployeePlanOrRelatedPerson))

def disasterInputs (q : FederalEvent) : Returns.Declared :=
   ⟨q.declared,q.earliestIncident,q.majorDisasterAndStafford408,q.person,disasterAct q.act,
     eligiblePlanStep q,authorizedEvent q && q.secretaryFoundAffectedTaxpayer,
     canAcceptStateRequest q.declared q.state,false,q.refundClaim.getD q.declared⟩

def protectedPeriod (q : FederalEvent) :=
  if q.earliestIncident.valid && q.declared.valid then
    (Returns.disasterPeriods (disasterInputs q)).mandatoryRange else none

def filingRelief (q : FederalEvent) :=
   q.act == .fileTaxReturn && ((Returns.personCovered q.person && (protectedPeriod q).isSome) ||
       (q.secretaryFoundAffectedTaxpayer && (discretionaryDates q).isSome))

def refundLookback (q : FederalEvent) :=
  q.refundClaim.any Date.valid &&
    (Returns.disasterPeriods {disasterInputs q with disregardedForFiling:=filingRelief q}).extendedLookback6511b2A

theorem no_state_only_mandatory (q : FederalEvent) (h : ¬q.majorDisasterAndStafford408) :
   protectedPeriod q=none := by
  simp [protectedPeriod,Returns.disasterPeriods,Returns.mandatory,disasterInputs,h]

theorem lookback_needs_filing (q : FederalEvent) (h : refundLookback q) :
   q.act = .fileTaxReturn ∧ (q.refundClaim.getD q.declared).stamp>20251226 := by
  simp [refundLookback,disasterInputs,Returns.disasterPeriods,filingRelief] at h
  grind

-- In the same area, repeat the individual determination for every
-- declaration. Overlapping ranges are a union, never extra days twice.
def federalPeriods (events : List FederalEvent) :=
    events.flatMap (fun x => (protectedPeriod x).toList ++ (discretionaryDates x).toList)

def anyReliefOn (events : List FederalEvent) (d : Date) :=
  (federalPeriods events).any (fun (a,b) => a.stamp≤d.stamp && d.stamp≤b.stamp)

theorem no_double_days (events other : List FederalEvent) (d : Date) :
   anyReliefOn (events++events) d = anyReliefOn events d ∧
   anyReliefOn (events++other) d = (anyReliefOn events d || anyReliefOn other d) := by
  simp [anyReliefOn,federalPeriods,List.flatMap_append]

def sameWindow (q : FederalEvent) (d : Date) :=
   let a := civilDay d
   let b := civilDay q.declared
   d.valid && max a b - min a b < Returns.extraDays q.declared

def disasterExample (day : Nat) : FederalEvent :=
   ⟨⟨2025,7,16⟩,⟨2025,7,day⟩,true,true,false,false,
     ⟨true,.flood,true,true,true,false⟩,true,.records,.fileTaxReturn,false,.none,
     none,true,[],some ⟨2025,12,27⟩⟩

theorem amended_disaster_rules :
   protectedPeriod (disasterExample 24)=some (⟨2025,7,16⟩,⟨2025,9,22⟩) ∧
   protectedPeriod (disasterExample 25)=some (⟨2025,7,16⟩,⟨2025,11,22⟩) ∧
   refundLookback (disasterExample 25)=true ∧
   refundLookback {disasterExample 25 with refundClaim:=some ⟨2025,12,26⟩}=false := by
  decide +kernel
end TaxLaw.CodeConstructionLaw
