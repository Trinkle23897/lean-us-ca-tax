import TaxLaw.StatutoryCheck
import TaxLaw.AgriculturalLandTitles

namespace TaxLaw.CheckHabitat
open Lean StatutoryCheck StateProcedureLaw

inductive Counterparty
  | restrictingAuthority | cityOrCountyWithJurisdiction
  deriving DecidableEq, Repr, ToJson

/-- restrictedBy identifies an existing, independently lawful habitat
    restriction. Other eligible values have been computed separately. -/
structure Facts where
  contract : RegularHabitat
  restrictedBy : HabitatAuthority
  ownerRequests : Bool
  enrolledUnder423_8 : Bool
  ownerConsentsToDesignation : Bool
  enforceableUnder422Or422_5Or402_1 : Bool
  value402_1 : Nat
  /-- The value under §§422.5, 423, 423.3, 423.5, 426 or 435, when eligible. -/
  otherEligibleValue : Option Nat
  deriving Repr, ToJson, FromJson

structure Effect where
  openLandOnGovernmentHabitatGround : Bool
  meets421f : Bool
  mustEnrollWith : Option Counterparty
  controllingValue423_8 : Option Nat
  noDesignationPowerWithoutConsent : Bool
  considerRestrictionWithoutContract : Bool
  deriving DecidableEq, Repr, ToJson

def party (x : Facts) : Option Counterparty :=
  if !x.ownerRequests then none
  else match x.restrictedBy with
    | .none => none
    | .federal => some .cityOrCountyWithJurisdiction
    | .stateOrSubdivision => some .restrictingAuthority

def effects (x : Facts) : Effect :=
  let d := x.contract
  let meets := RestrictedLand.habitat d.acresTimes100 d.years d.governmentPartyStateOrFederal
    d.nativeMigratoryAndNativePasture d.federalWaterfowlWaterByContract x.enrolledUnder423_8
  let price := min x.value402_1 (x.otherEligibleValue.getD x.value402_1)
  ⟨x.restrictedBy != .none,meets,party x,if x.enrolledUnder423_8 then some price else none,
    !x.ownerConsentsToDesignation,x.enforceableUnder422Or422_5Or402_1⟩

abbrev contractDefinition (x : Facts) : Prop :=
  let d := x.contract
  d.governmentPartyStateOrFederal ∧ d.nativeMigratoryAndNativePasture ∧
    d.federalWaterfowlWaterByContract ∧ d.years ≥ 10 ∧
    (x.enrolledUnder423_8 ∨ 150*100 ≤ d.acresTimes100)

def terms (x : Facts) (e : Effect) : Prop :=
  (e.openLandOnGovernmentHabitatGround ↔ x.restrictedBy ≠ .none) ∧
  (e.meets421f ↔ contractDefinition x) ∧
  e.mustEnrollWith =
    (if x.restrictedBy = .federal ∧ x.ownerRequests then some .cityOrCountyWithJurisdiction
     else if x.restrictedBy = .stateOrSubdivision ∧ x.ownerRequests then some .restrictingAuthority
     else none) ∧
  e.controllingValue423_8 =
    (if x.enrolledUnder423_8 then
      some (match x.otherEligibleValue with
        | none => x.value402_1
        | some competing => if competing < x.value402_1 then competing else x.value402_1)
    else none) ∧
  (e.noDesignationPowerWithoutConsent ↔ ¬x.ownerConsentsToDesignation) ∧
  e.considerRestrictionWithoutContract = x.enforceableUnder422Or422_5Or402_1

theorem reading (x : Facts) (e : Effect) : effects x = e ↔ terms x e := by
  have k : (effects x).meets421f ↔ contractDefinition x := by
    simp [effects,RestrictedLand.habitat,contractDefinition]
    grind
  have h : party x =
      (if x.restrictedBy = .federal ∧ x.ownerRequests then some .cityOrCountyWithJurisdiction
       else if x.restrictedBy = .stateOrSubdivision ∧ x.ownerRequests then some .restrictingAuthority
       else none) := by
    cases a : x.restrictedBy <;> cases b : x.ownerRequests <;> simp [party,a,b]
  simp only [terms,← k,← h]
  cases a : x.otherEligibleValue <;> cases e <;>
    simp [effects,a] <;> grind

def confirmTerms : Outcome Effect :=
  .needs "Reconcile enrollment with contract term, use, parties and federal water eligibility"

def result (x : Facts) : Outcome Effect :=
  if x.enrolledUnder423_8 && x.restrictedBy == .none then .needs "Verify the government restriction"
  else if x.enrolledUnder423_8 && !(effects x).meets421f then confirmTerms
  else if x.enrolledUnder423_8 && x.contract.acresTimes100 < 15000 then .special (effects x)
  else .ordinary (effects x)

def interpretation (x : Facts) (y : Outcome Effect) : Prop :=
  if x.restrictedBy = .none ∧ x.enrolledUnder423_8 then y = .needs "Verify the government restriction"
  else if x.enrolledUnder423_8 ∧ ¬contractDefinition x then y = confirmTerms
  else ∃ v, terms x v ∧
    (if x.enrolledUnder423_8 ∧ x.contract.acresTimes100 < 150*100 then y = .special v else y = .ordinary v)

theorem agrees (x : Facts) (y : Outcome Effect) : result x = y ↔ interpretation x y := by
  have k := ((reading x (effects x)).mp rfl).2.1
  simp [result,interpretation,← reading]
  grind

def smaller : Facts := ⟨⟨14999,10,true,true,true⟩,.federal,true,true,true,true,180000,some 165000⟩

theorem acreage :
    result smaller = .special ⟨true,true,some .cityOrCountyWithJurisdiction,some 165000,false,true⟩ ∧
    (effects {smaller with enrolledUnder423_8 := false}).meets421f = false ∧
    (effects {smaller with enrolledUnder423_8 := false, contract.acresTimes100 := 15000}).meets421f ∧
    result {smaller with contract.years := 9} = confirmTerms ∧
    result {smaller with contract.federalWaterfowlWaterByContract := false} = confirmTerms ∧
    (effects {smaller with restrictedBy := .stateOrSubdivision}).mustEnrollWith =
      some .restrictingAuthority := by decide +kernel

def habitat := rule interpretation result agrees smaller

end TaxLaw.CheckHabitat
