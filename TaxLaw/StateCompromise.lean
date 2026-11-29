import TaxLaw.LegacyLien
namespace TaxLaw.Legacy
open Lean SourceReading Succession
open California (Date)

inductive Place where | state | territory | possession | dc | foreign
  deriving DecidableEq
def placeIn (p : Place) := p != .foreign
structure Domicile where
  californiaClaims : Bool
  otherClaimants : Nat
  everyLawSimilar : Bool
  compatiblePowersAndActualBindingAgreement : Bool
  deriving Repr, ToJson, FromJson
def dispute (t : Domicile) := t.californiaClaims && t.otherClaimants ≥ 1

structure Compromise where
  issue : Domicile
  lawfulWrittenWithAllAndOfficialRepresentatives : Bool
  agreedCAWithChargesCents : Nat
  agreedOthersCents : List Nat
  submitted : Option Date
  paidOn : Option Date
  minimumCreditCents : Nat
  deriving Repr, ToJson, FromJson
def validAgreement (v : Compromise) :=
  dispute v.issue && v.lawfulWrittenWithAllAndOfficialRepresentatives &&
    v.agreedOthersCents.length == v.issue.otherClaimants
def startsInterest (s : Compromise) : Option Date := do
  let a ← s.submitted
  let last := plusDays a 90
  if within s.paidOn last then none else some (plusDays last 1)
def topUp (v : Compromise) : Option Nat :=
  let all := v.agreedCAWithChargesCents+v.agreedOthersCents.sum
  if all ≥ v.minimumCreditCents then some 0 else
    if all == 0 then none else
      some (DRD.ratio v.agreedCAWithChargesCents all (v.minimumCreditCents-all))

def otherDomicile : Article "CA:13801" :=
  ⟨direct (fun v : Bool × Nat × Nat × Nat => v.1)
      (fun (_,principal,interest,penalty) => ("Controller may compromise with representative",principal+interest+penalty))⟩
def interstate : Article "CA:13810" :=
  ⟨direct validAgreement (fun v => (v.submitted.isSome,v.agreedCAWithChargesCents,startsInterest v))⟩
def includedPlaces : Article "CA:13810.1" := ⟨direct (fun _ => true) placeIn⟩
def uniformConstruction : Article "CA:13810.2" :=
  ⟨direct (fun adopting : Bool => adopting) (fun _ => "construe to make law of enacting states uniform")⟩
def uniformCompromise : Article "CA:13810.3" :=
  ⟨direct (fun articleUsed : Bool => articleUsed) (fun _ => "Uniform Act on Interstate Compromise of Death Taxes")⟩
def noCutoff : Article "CA:13810.4" :=
  ⟨direct (fun q : Domicile × Date => q.2.valid) (fun v => dispute v.1)⟩
def locations : Article "CA:13820.10" := ⟨includedPlaces.rule⟩
def uniformDomicile : Article "CA:13820.11" := ⟨uniformConstruction.rule⟩
def titleInterstate : Article "CA:13820.12" :=
  ⟨direct (fun articleUsed : Bool => articleUsed) (fun _ => "Uniform Act on Interstate Arbitration of Death Taxes")⟩
def similarStates (u : Domicile) := dispute u && u.everyLawSimilar
def similar : Article "CA:13820.9" := ⟨direct (fun _ => true) similarStates⟩
def eachEstate : Article "CA:13820.13" :=
  ⟨direct (fun q : Domicile × Date => q.2.valid) (fun q => similarStates q.1)⟩
def preservedTerms : Article "CA:13820.7" :=
  ⟨direct validAgreement (fun x => ("may settle at any time",x.agreedCAWithChargesCents))⟩
theorem no_excess_agreement (v : Compromise)
   (h : v.minimumCreditCents ≤ v.agreedCAWithChargesCents+v.agreedOthersCents.sum) : topUp v = some 0 :=
  by simp [topUp,h]
end TaxLaw.Legacy
