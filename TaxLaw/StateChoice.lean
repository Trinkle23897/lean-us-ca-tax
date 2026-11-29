import TaxLaw.FederalCutoff
import TaxLaw.Community

namespace TaxLaw.Conform
open SourceReading Lean
open California (Date)

inductive ElectionMode where
  | election | application | consent
  deriving DecidableEq, Repr, ToJson, FromJson

structure Election where
  mode : ElectionMode
  allowedHere : Bool
  correspondingFederalProvisionApplies : Bool
  properUS : Bool
  overridesDeemedElection : Bool
  choiceForPeriodBeforeBecomingSubject : Bool
  distinctExpresslyAuthorized : Bool
  differentTreatmentRequested : Bool
  separateFTBProperlyFiled : Bool
  copyRequested : Bool
  deriving Repr, ToJson, FromJson

def mayChange (e : Election) :=
  !e.correspondingFederalProvisionApplies || !e.choiceForPeriodBeforeBecomingSubject ||
    e.distinctExpresslyAuthorized

structure Choice where
  regularFederalTreatmentDeemed : Bool
  distinctTreatmentAllowed : Bool
  mustSupplyRequestedCopy : Bool
  deriving Repr, DecidableEq, ToJson

def decided (x : Election) : Choice :=
  let distinct := x.allowedHere && (x.differentTreatmentRequested || !x.properUS) &&
    mayChange x && x.separateFTBProperlyFiled
  let binding := x.allowedHere && x.correspondingFederalProvisionApplies &&
    x.properUS && !x.overridesDeemedElection
  ⟨binding && !distinct,distinct,binding && x.copyRequested⟩

theorem moves_to_state (x : Election) (old : x.choiceForPeriodBeforeBecomingSubject = true)
    (applies : x.correspondingFederalProvisionApplies = true) (noPermission : x.distinctExpresslyAuthorized = false) :
    (decided x).distinctTreatmentAllowed = false ∧
    (decided {x with properUS := false}).distinctTreatmentAllowed = false := by
  simp [decided,mayChange,old,applies,noPermission]

theorem same_method (x : Election) (k : ElectionMode) :
    decided {x with mode := k} = decided x ∧
    ((decided x).distinctTreatmentAllowed = true →
       (decided x).regularFederalTreatmentDeemed = false ∧ x.separateFTBProperlyFiled = true) := by
  constructor
  · rfl
  · simp [decided]; grind

def electionExample (permission : Bool) : Election :=
  ⟨.election,true,true,true,false,true,permission,true,true,true⟩

inductive UsePartner where
  | medical105b106a162l162n213aOrDependentThere
  | differentEntityClassification10_10point2_11
  | disqualifies401a
  | disqualifiesTaxFavoredAccount
  | other
  deriving DecidableEq

structure PartnershipStatus where
  start : Nat
  relationship297 : Bool
  former : Bool
  individualPart10 : Bool
  inParts10_10point2_10point7_11 : Bool
  provision : UsePartner

def partner (s : PartnershipStatus) :=
  s.relationship297 && (if 2007 ≤ s.start then
    s.inParts10_10point2_10point7_11 &&
      (s.provision == .medical105b106a162l162n213aOrDependentThere || s.provision == .other)
  else s.start ≥ 2002 && s.individualPart10 && !s.former &&
    s.provision == .medical105b106a162l162n213aOrDependentThere)

def formerSpouse : Article "CA:17021" :=
  ⟨direct (fun x : Bool × Bool => x.1 && x.2) (fun _ => "Former spouse after divorce or termination")⟩
def domesticPartners : Article "CA:17021.7" :=
  ⟨direct partner (fun x => if x.former then "Former spouse" else "Spouse")⟩

theorem california_spouses :
    partner ⟨2025,true,false,true,true,.other⟩ = true ∧
    Community.federalStatus .registeredJointCA = .single ∧
    Community.stateStatus .registeredJointCA = .mfj ∧
    partner ⟨2025,true,false,true,true,.disqualifies401a⟩ = false := by decide

end TaxLaw.Conform
