import TaxLaw.CheckEmergencyServices

namespace TaxLaw.CheckWirelineService

open Lean StatutoryCheck
open CheckEmergencyServices (Territory)

/-- Outbound communication is the service test. The number counts concurrent
    outbound 911 calls using this service at this physical site. -/
inductive Access911 where
  | unavailable
  | communicates (concurrentCalls : Nat)
  deriving Repr, ToJson, FromJson, DecidableEq

inductive FeatureKind where
  | directInwardDialingNumber | extension | similarFeature
  deriving Repr, ToJson, FromJson

inductive UnitExamined where
  | serviceLine
  | feature (kind : FeatureKind) (routesInbound provides911Access : Bool)
  deriving Repr, ToJson, FromJson

structure Facts where
  localExchange : Bool
  physicalSite : Territory
  service911 : Access911
  service988 : Bool
  unit : UnitExamined
  deriving Repr, ToJson, FromJson

/-- The first three fields read §41007.2 for TY2025. The last compares the
    service definitions in the statute and 18 CCR 2436(a)(28) from October 1.
    The site ceiling applies once across the service, including when the
    feature being examined is itself excluded. -/
structure Classification where
  statutoryService : Bool
  chapterTwoUnit : Bool
  siteConcurrentLimit : Option Nat
  serviceUnderBothTextsFromOctober1 : Outcome Bool
  deriving Repr, ToJson, DecidableEq

def singleSystem :=
  "Confirm the charging treatment from 2025-10-01. RTC 41007.2(a),(d) admit either system. 18 CCR 2436(a)(28) says both."

def run (x : Facts) : Outcome Classification :=
  let outbound := x.service911 != .unavailable
  let service := x.localExchange && x.physicalSite.withinCaliforniaExterior &&
    (outbound || x.service988)
  let excluded := match x.unit with
    | .serviceLine => false
    | .feature _ routes hasAccess => routes && !hasAccess
  let calls := match x.service911 with
    | .unavailable => 0
    | .communicates n => n
  let october := if service && !(outbound && x.service988) then
    .needs singleSystem else .ordinary service
  .ordinary ⟨service, service && !excluded, if service then some calls else none, october⟩

def predict (x : Facts) : Classification :=
  let admitted := match x.unit with
    | .feature _ true false => false
    | _ => true
  match x.localExchange, x.physicalSite.withinCaliforniaExterior, x.service911, x.service988 with
  | true, true, .communicates n, true => ⟨true, admitted, some n, .ordinary true⟩
  | true, true, .communicates n, false => ⟨true, admitted, some n, .needs singleSystem⟩
  | true, true, .unavailable, true => ⟨true, admitted, some 0, .needs singleSystem⟩
  | _, _, _, _ => ⟨false, false, none, .ordinary false⟩

theorem cases_by_service_and_feature (x : Facts) : run x = .ordinary (predict x) := by
  obtain ⟨localService, ⟨here, _, _⟩, first, second, unit⟩ := x
  cases localService <;> cases here <;> cases first <;> cases second <;>
    cases unit with
    | serviceLine => rfl
    | feature kind routes hasAccess => cases routes <;> cases hasAccess <;> rfl

def law (x : Facts) (y : Outcome Classification) : Prop := y = .ordinary (predict x)

theorem agrees (x : Facts) (y : Outcome Classification) : run x = y ↔ law x y := by
  rw [cases_by_service_and_feature]
  exact eq_comm

def office : Facts :=
  ⟨true, ⟨true, false, false⟩, .communicates 3, true, .feature .extension true false⟩

def statutory := rule law run agrees office

theorem statutory_text (x : Facts) : statutory.run x = .ordinary (predict x) :=
  cases_by_service_and_feature x

theorem feature_cannot_use_site_capability (k : FeatureKind) (n : Nat) :
    statutory.run {office with service911 := .communicates n, unit := .feature k true false} =
        .ordinary ⟨true, false, some n, .ordinary true⟩ ∧
    statutory.run {office with service911 := .communicates n, unit := .feature k true true} =
        .ordinary ⟨true, true, some n, .ordinary true⟩ := by
  constructor <;> rfl

theorem mixed_site_extension :
    CheckEmergencyServices.wireRun ⟨true, true, 3, true, true⟩ = .ordinary ⟨true, true, 3⟩ ∧
    statutory.run office = .ordinary ⟨true, false, some 3, .ordinary true⟩ := by
  constructor <;> rfl

theorem single_endpoint_october :
    statutory.run {office with service988 := false, unit := .serviceLine} =
        .ordinary ⟨true, true, some 3, .needs singleSystem⟩ ∧
    statutory.run {office with service911 := .unavailable} =
        .ordinary ⟨true, false, some 0, .needs singleSystem⟩ := by
  constructor <;> rfl

end TaxLaw.CheckWirelineService
