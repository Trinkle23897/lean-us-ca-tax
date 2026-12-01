import TaxLaw.StatutoryCheck
import TaxLaw.AutoInterest
import TaxLaw.CheckFederalEnergyCosts

namespace TaxLaw.CheckFederalCarSecurity
open Lean StatutoryCheck

open California (Date)
open Interest (Car CarKind Financing)

inductive Borrower where
  | individual | decedentEstate | nongrantorPortion | other
  deriving Repr, DecidableEq, ToJson, FromJson

-- Prior deliveries after sale, registration or title. A delivery to
-- another joint purchaser is delivery to the taxpayer.
inductive Delivery where
  | dealer (heldPrimarilyForOrdinarySale : Bool)
  | other (daysToReturn : Option Nat)
  deriving Repr, ToJson, FromJson

def Delivery.disregarded : Delivery → Bool
  | .dealer stock => stock
  | .other days => days.any (· ≤ 30)

structure Automobile where
  kind : CarKind
  roadNotOnlyRails : Bool
  wheels : Nat
  cleanAirTitleII : Bool
  gvwrLbs : Nat
  usFinalAssemblyWithMechanicalParts : Bool
  loanTreatsAsNew : Bool
  deliveriesBeforeFirstJointPurchaser : List Delivery
  returnedByBuyerWithinThirtyDays : Bool
  deriving Repr, ToJson, FromJson

def Automobile.vehicle (a : Automobile) : Car :=
  ⟨a.kind,a.loanTreatsAsNew && !a.returnedByBuyerWithinThirtyDays &&
      a.deliveriesBeforeFirstJointPurchaser.all Delivery.disregarded,
    a.roadNotOnlyRails,a.wheels,a.cleanAirTitleII,a.gvwrLbs,a.usFinalAssemblyWithMechanicalParts⟩

def automobile (a : Automobile) : Prop :=
  a.roadNotOnlyRails ∧ 2 ≤ a.wheels ∧ a.kind ≠ .other ∧ a.cleanAirTitleII ∧
  a.gvwrLbs < 14000 ∧ a.usFinalAssemblyWithMechanicalParts ∧ a.loanTreatsAsNew ∧
  a.returnedByBuyerWithinThirtyDays = false ∧
    ∀ d ∈ a.deliveriesBeforeFirstJointPurchaser, d.disregarded = true

theorem passenger_equivalence (a : Automobile) :
    Interest.vehicle a.vehicle = true ↔ automobile a := by
  simp [Interest.vehicle,Automobile.vehicle,automobile,List.all_eq_true]
  grind

inductive Priority where
  | firstVoluntary | firstAgreementPendingRecording | juniorOrUnsecured
  deriving Repr, DecidableEq, ToJson, FromJson

inductive Collateral where
  | initial (security : Priority)
  | substitute (unforeseen : Bool) (car : Automobile) (security : Priority)
  | removedOnRepossessionOrInsuredLoss (obligorStillLiable : Bool)
  | released
  deriving Repr, ToJson, FromJson

def secured : Collateral → Bool
  | .initial p => p != .juniorOrUnsecured
  | .substitute unforeseen a p => unforeseen && Interest.vehicle a.vehicle && p != .juniorOrUnsecured
  | .removedOnRepossessionOrInsuredLoss liable => liable
  | .released => false

inductive Succession where
  | estate | survivingJointOwner | beneficiaryByContractOrLaw | distributionToLegateeOrHeir
  | trustDistributionAtDeath | otherTransfer
  deriving Repr, DecidableEq, ToJson, FromJson

structure Purchase where
  originalBorrower : Borrower
  date : Date
  car : Automobile
  federalOwnershipAndStateTitle : Bool
  financing : Financing
  initialSecurity : Priority
  related267bOr707b1 : Bool
  -- Expected aggregate use during ownership at origination, measured
  -- on a common time scale. Personal includes employee-service use.
  borrowerOrBeneficiaryPersonal : Nat
  theirSpousesAnd152RelativesPersonal : Nat
  remainingUse : Nat
  deriving Repr, ToJson, FromJson

def purchased (x : Purchase) :=
  let userTime := x.borrowerOrBeneficiaryPersonal+x.theirSpousesAnd152RelativesPersonal
  x.originalBorrower != .other && 2025 ≤ x.date.year &&
    x.federalOwnershipAndStateTitle && x.financing != .lease &&
    x.initialSecurity != .juniorOrUnsecured && !x.related267bOr707b1 &&
    Interest.vehicle x.car.vehicle && userTime > x.remainingUse

def coveredPurchase (x : Purchase) : Prop :=
  let personal := x.borrowerOrBeneficiaryPersonal+x.theirSpousesAnd152RelativesPersonal
  2*personal > personal+x.remainingUse ∧ x.originalBorrower ≠ .other ∧
  x.date.year > 2024 ∧ x.related267bOr707b1 = false ∧
  x.federalOwnershipAndStateTitle ∧ x.financing ≠ .lease ∧
  x.initialSecurity ≠ .juniorOrUnsecured ∧ automobile x.car

theorem origination (x : Purchase) : purchased x = true ↔ coveredPurchase x := by
  simp [purchased,coveredPurchase,passenger_equivalence]
  grind

def pickup : Automobile :=
  ⟨.pickup,true,4,true,13999,true,true,[.dealer true,.other (some 30)],false⟩

def original : Purchase :=
  ⟨.individual,⟨2025,1,15⟩,pickup,true,.purchase,.firstAgreementPendingRecording,false,20,31,49⟩

theorem prior_delivery_and_use_boundaries :
    purchased original ∧
    purchased {original with remainingUse := 51} = false ∧
    purchased {original with car := {pickup with gvwrLbs := 14000}} = false ∧
    purchased {original with car := {pickup with deliveriesBeforeFirstJointPurchaser :=
      [.other (some 31)]}} = false ∧
    secured (.substitute true pickup .firstVoluntary) ∧
    secured (.substitute false pickup .firstVoluntary) = false := by decide +kernel

end TaxLaw.CheckFederalCarSecurity
