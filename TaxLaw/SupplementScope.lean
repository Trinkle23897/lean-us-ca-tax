import TaxLaw.SiteSystems

namespace TaxLaw.Supp
open Lean California SourceReading

inductive PropertyKind where
  | manufactured5800 | real | separateFixture | newPublicMonthToMonth (fullValue : Nat)
  | other
  deriving Repr, ToJson, FromJson

def propertyIn : PropertyKind → Bool
  | .manufactured5800 | .real => true
  | .newPublicMonthToMonth v => v > 50000
  | _ => false

structure Subject where
  governedByXIIIA : Bool
  property : PropertyKind
  taxableEvent : Bool
  chapterAuthorized : Bool
  deriving Repr, ToJson, FromJson

def place (x : Subject) := x.governedByXIIIA && propertyIn x.property && x.taxableEvent && x.chapterAuthorized
def fiscal (atDate : Date) := if atDate.month ≥ 7 then atDate.year else atDate.year-1
def rate (ordinary excess : Nat) := ordinary+excess
def taxable (adjusted full : Nat) (statePart : Option Nat) := statePart.getD (min adjusted full)

def limitedPurpose : Article "CA:75" :=
  ⟨direct (fun _ => true) (fun x => (place x, "No inference as to other provisions"))⟩
def additional : Article "CA:75.1" :=
  ⟨direct (fun x : Bool × Int × Int => !x.1) (fun x => x.2.1+x.2.2)⟩
def currentRoll : Article "CA:75.2" := ⟨direct Date.valid fiscal⟩
def nextRoll : Article "CA:75.3" := ⟨direct Date.valid (fun d => fiscal d + 1)⟩
def currentRate : Article "CA:75.4" := ⟨direct (fun _ : Nat × Nat => true) (fun x => rate x.1 x.2)⟩
def propertyScope : Article "CA:75.5" := ⟨direct (fun _ => true) propertyIn⟩
def boundary : Article "CA:75.6" :=
  ⟨direct Date.valid (fun d => (Date.mk (fiscal d) 7 1,Date.mk (fiscal d+1) 6 30))⟩
def supplementalRoll : Article "CA:75.7" := ⟨direct (fun _ => true) place⟩
def newValue : Article "CA:75.8" :=
  ⟨direct (fun x : Subject × Date × Nat => place x.1 && x.2.1.valid)
      (fun x => (x.2.1,x.2.2))⟩
def carried : Article "CA:75.9" :=
  ⟨direct (fun _ : Nat × Nat × Option Nat => true) (fun x => taxable x.1 x.2.1 x.2.2)⟩

theorem subject_boundaries :
    propertyIn (.newPublicMonthToMonth 50000) = false ∧ propertyIn (.newPublicMonthToMonth 50001) = true ∧
    fiscal ⟨2025,6,30⟩ = 2024 ∧ fiscal ⟨2025,7,1⟩ = 2025 := by decide +kernel

inductive EventValue where
  | changedInterest (fullCash : Nat) (baseUnder68 : Option Nat)
  | physicalConstructionOrDiscovery (fullCash : Nat)
  | removal (remainingValue51b : Nat)

def appraise : EventValue → Nat
  | .changedInterest cash relief => relief.getD cash
  | .physicalConstructionOrDiscovery cash | .removal cash => cash

def appraisal : Article "CA:75.10" :=
  ⟨direct (fun r : Nat × EventValue => r.1 ≥ 1983) (fun r => appraise r.2)⟩
def escaped : Article "CA:75.13" := ⟨direct place (fun _ => false)⟩
def constitutional : Article "CA:75.14" := ⟨direct (fun _ => true) place⟩
def fixtureReport : Article "CA:75.15" :=
  ⟨direct (fun x : Date × Date × Bool × Bool =>
    x.1.stamp ≥ 19870301 && x.1.stamp < x.2.1.stamp && x.2.2.1 && !x.2.2.2)
      (fun _ => "Report taxable standalone fixture movements, dates and costs annually, one prorated bill")⟩
def inflation : Article "CA:75.18" :=
  ⟨direct (fun x : Date × Nat × BaseYear.Annual =>
     x.1.valid && x.1.stamp ≥ 19970701 && x.1.month ≤ 6)
    (fun x => (Date.mk (x.1.year+1) 1 1,BaseYear.inflate x.2.1 x.2.2))⟩

structure Construction where
  parcelsUnderMapAct : Nat
  recordedMap : Bool
  singleFamilyRequiredExceptPublic : Bool
  presumptionRebutted : Bool
  intendsOwnUse : Bool
  noticeDaysAfterStart : Option Int
  functionallyAvailable : Date
  firstNonIncidentalUseOrLease : Option Date
  firstUnrecordedOwnershipSale : Option Date
  deriving Repr, ToJson, FromJson

def presumed (x : Construction) :=
  x.parcelsUnderMapAct ≥ 5 && x.recordedMap && x.singleFamilyRequiredExceptPublic
def noticed (x : Construction) := !x.intendsOwnUse && x.noticeDaysAfterStart.any (· ≤ 30)
def earlier (a b : Option Date) : Option Date :=
  match a,b with
  | some x, some y => some (if x.stamp ≤ y.stamp then x else y)
  | _, none => a
  | none, _ => b

def completion (x : Construction) :=
  if noticed x || (presumed x && !x.presumptionRebutted) then x.firstNonIncidentalUseOrLease
  else earlier (some x.functionallyAvailable) x.firstNonIncidentalUseOrLease

def reportBy (x : Construction) :=
  if noticed x || presumed x then
    (earlier x.firstNonIncidentalUseOrLease x.firstUnrecordedOwnershipSale).map (Statute.plusDays 45)
  else none

def built : Article "CA:75.12" :=
  ⟨direct (fun _ => true) (fun x => (completion x,reportBy x,"§482 if mandatory notice omitted"))⟩

def developer (parcels : Nat) : Construction :=
  ⟨parcels,true,true,false,false,none,⟨2025,5,1⟩,none,none⟩
theorem builder_presumption :
    completion (developer 5) = none ∧ completion (developer 4) = some ⟨2025,5,1⟩ ∧
    completion {developer 5 with presumptionRebutted := true} = some ⟨2025,5,1⟩ ∧
    completion {developer 4 with noticeDaysAfterStart := some 30} = none ∧
    completion {developer 4 with noticeDaysAfterStart := some 31} = some ⟨2025,5,1⟩ := by decide +kernel
end TaxLaw.Supp
