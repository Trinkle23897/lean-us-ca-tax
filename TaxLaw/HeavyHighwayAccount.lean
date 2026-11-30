import TaxLaw.HighwayPeriod
namespace TaxLaw.RetailTransactionsLaw
open Lean
open SpecialExcise

/-! One owner, no increase in weight. The expected mileage test
differs between §4483(d)(1)(A) and the 2025 Form 2290 instructions.
Keep both decisions. Final exemption or credit uses actual mileage. -/
structure HighwayUse where
 weight : RoadWeight
 purpose : SpecialUse
 period : TaxPeriod
 ownedByUnitedStates : Bool
 reportedVehicles : Nat
 milesReasonablyExpected : Nat
 informationAtStart : Bool
 actualMiles : Nat
 endInformationFurnishedOrWaived : Bool
 alreadyPaidCents : Nat
 deriving Repr, ToJson, FromJson

def mileageInputs (x : HighwayUse) (t : HighwayTerms) : RoadUse :=
 ⟨x.weight.equippedVehicle,measuredTrailer x.weight,x.weight.combinedMaximumCustomaryLoad,
   t.exemptFrom4481,farmVehicle x.purpose,timber x.purpose,
   x.milesReasonablyExpected,x.informationAtStart,x.actualMiles,
   x.endInformationFurnishedOrWaived,false,false⟩

inductive Payer4481 where
 | registrantOrPersonRequiredToRegister | federalOperatingAgency
 deriving Repr, ToJson, DecidableEq

structure HighwayAccount where
 payer : Payer4481
 electronicUnderStatute : Bool
 pounds : Nat
 months : Nat
 proratedCents : Nat
 section4483InitialSuspension : Bool
 instructionsInitialSuspension : Bool
 discontinuedByMileage : Bool
 statutoryFinalCents : Nat
 instructionsFinalCents : Nat
 statutoryUnpaidCents : Nat
 statutoryOverpaidCents : Nat
 deriving Repr, ToJson, DecidableEq

def periodCharge (x : HighwayUse) (t : HighwayTerms) :=
 let annual := annualCents (mileageInputs x t)
 (annual * ownedMonths x.period + 6)/12

def limitedMiles (x : HighwayUse) (t : HighwayTerms) :=
 x.actualMiles ≤ t.mileageLimit && x.endInformationFurnishedOrWaived

def finalCharge (x : HighwayUse) (t : HighwayTerms) (textual : Bool) :=
 let gross := periodCharge x t
 if limitedMiles x t && (hold textual (mileageInputs x t) || x.alreadyPaidCents ≥ gross)
 then 0 else gross

def highwayAmounts (x : HighwayUse) (t : HighwayTerms) : HighwayAccount :=
 let m := mileageInputs x t
 let first := hold true m
 let due := finalCharge x t true
 ⟨if x.ownedByUnitedStates then .federalOperatingAgency else .registrantOrPersonRequiredToRegister,
  x.reportedVehicles ≥ 25,pounds m,ownedMonths x.period,periodCharge x t,
  first,hold false m,first && x.actualMiles > t.mileageLimit,
  due,finalCharge x t false,due-x.alreadyPaidCents,x.alreadyPaidCents-due⟩

def coveringHighwayUse (x : HighwayUse) :=
 x.weight.highwayMotorVehicle && x.weight.equippedVehicle>0 && calendarConsistent x.period

def highwayAccount (x : HighwayUse) : Option HighwayAccount :=
 if coveringHighwayUse x then (highwayTerms x.purpose).map (highwayAmounts x) else none

theorem due_for_highway_use (x : HighwayUse) (v : HighwayAccount) :
 highwayAccount x=some v ↔ x.weight.highwayMotorVehicle ∧ x.weight.equippedVehicle>0 ∧
    calendarConsistent x.period ∧ ∃ t, highwayTerms x.purpose=some t ∧ v=highwayAmounts x t := by
 cases h : highwayTerms x.purpose <;> simp [highwayAccount,coveringHighwayUse,h] <;> grind

theorem balance_after_payment (x : HighwayUse) (a : HighwayAccount) (h : highwayAccount x=some a) :
    a.statutoryUnpaidCents + x.alreadyPaidCents = a.statutoryFinalCents + a.statutoryOverpaidCents ∧
    (a.statutoryOverpaidCents=0 ∨ a.statutoryUnpaidCents=0) := by
 obtain ⟨_,_,_,_,_,rfl⟩ := (due_for_highway_use x a).mp h
 simp only [highwayAmounts];omega

theorem payment_at_limit (x : HighwayUse) (t : HighwayTerms)
    (atCap : x.actualMiles=t.mileageLimit) (proof : x.endInformationFurnishedOrWaived)
    (paid : x.alreadyPaidCents ≥ periodCharge x t) :
    (highwayAmounts x t).statutoryOverpaidCents=x.alreadyPaidCents := by
 simp [highwayAmounts,finalCharge,limitedMiles,atCap,proof,paid]

theorem limit_exceeded (x : HighwayUse) (t : HighwayTerms) (h : x.actualMiles>t.mileageLimit) :
 (highwayAmounts x t).statutoryFinalCents=periodCharge x t ∧
 (highwayAmounts x t).instructionsFinalCents=periodCharge x t := by
 simp [highwayAmounts,finalCharge,limitedMiles,Nat.not_le.mpr h]

def hauler (expected actual paid : Nat) : HighwayUse :=
 ⟨carried,{},⟨⟨2025,7,1⟩,none⟩,false,25,expected,true,actual,true,paid⟩
end TaxLaw.RetailTransactionsLaw
