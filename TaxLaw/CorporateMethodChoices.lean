import TaxLaw.LeasesAndBeneficiaries
namespace TaxLaw.ExpenseLaw
open Lean
open Machine (Modification Salvage Building)
deriving instance Repr, ToJson, FromJson for Modification, Salvage, Building

/-- A prescribed post-enactment agreement. Initiator has the
    burden of showing circumstances overlooked on adoption.
    The year supplied is the taxable year of *service* of
    the written notice. False releases the §24351 bar only. -/
def staysBinding (s : Modification) :=
  if s.writtenLifeAndRateAgreement then some (Machine.binds s) else none

theorem notice_before_effect (s : Modification) (v : Bool) :
   staysBinding s=some v ↔ s.writtenLifeAndRateAgreement ∧
       (¬v ↔ s.initiatorEstablishedNewCircumstances ∧
          ∃ y, s.writtenRegisteredOrCertifiedNoticeYear=some y ∧ y≤s.year) := by
  cases v <;> cases h : s.writtenRegisteredOrCertifiedNoticeYear <;>
    simp [staysBinding,Machine.binds,h] <;> grind

/-- Currently declining balance, contrary agreement. Permission
    to elect under FTB regulations, with no time restriction. -/
def maySwitch (x : Bool × Bool) := x.1 && !x.2

theorem elective_straight_line (s : Bool × Bool) (v : Bool) :
   some (maySwitch s)=some v ↔ (v ↔ s.1 ∧ ¬s.2) := by
  cases v <;> simp [maySwitch] <;> grind

/-- §24352.5 uses adjusted gain basis as of the required
    determination date. A reduction cannot exceed salvage. -/
def reducedValue (s : Salvage) :=
   if s.depreciablePersonalOtherThanLivestock && s.life≥3 &&
       s.reduction≤min s.salvage (s.basisAtDetermination/10) then
     some (s.salvage-s.reduction) else none

theorem optional_reduction (s : Salvage) (v : Nat) :
   reducedValue s=some v ↔ s.depreciablePersonalOtherThanLivestock ∧ s.life≥3 ∧
      s.reduction*10≤s.basisAtDetermination ∧ s.reduction+v=s.salvage := by
  by_cases h : s.depreciablePersonalOtherThanLivestock <;> simp [reducedValue,h];omega

/-- §24354.1: domestic building, acquired after 1970,
    outside the grandfather provisions. Describes DB only.
    Owner occupancy counts at rental value in the denominator. -/
def limitBuilding (x : Building) :=
  if 0<x.grossImputingOwnerUse ∧ x.fromDwellings≤x.grossImputingOwnerUse ∧
      3≤x.usefulLife then some (Machine.multiplier x) else none

def CeilingDB (x : Building) (v : Option Nat) :=
 let housing := 100*x.fromDwellings≥80*x.grossImputingOwnerUse
 x.grossImputingOwnerUse>0 ∧ x.fromDwellings≤x.grossImputingOwnerUse ∧ x.usefulLife≥3 ∧
 ((x.newBuilding ∧ (housing ∧ v=some 200 ∨ ¬housing ∧ v=some 150)) ∨
  (¬x.newBuilding ∧ ((housing ∧ x.usefulLife≥20 ∧ v=some 125) ∨
                    ((¬housing ∨ x.usefulLife<20) ∧ v=none))))

theorem useful_life_and_rent (x : Building) (v : Option Nat) :
    limitBuilding x=some v ↔ CeilingDB x v := by
  simp [limitBuilding,Machine.multiplier,CeilingDB];grind

def changeRates (served : Nat) : Modification := ⟨true,true,some served,2025⟩
def writeDown (reduction : Nat) : Salvage := ⟨true,3,10000,1600,reduction⟩
def housingPart (amount : Nat) : Building := ⟨false,20,100000,amount⟩
end TaxLaw.ExpenseLaw
