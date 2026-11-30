import TaxLaw.HighwayExemptions
namespace TaxLaw.RetailTransactionsLaw
open Lean
open California SpecialExcise

def julyYear (d : Date) := if d.month < 7 then d.year-1 else d.year
def sinceJuly (d : Date) := if d.month < 7 then d.month+5 else d.month-7
def monthsAvailable (y : Nat) := if y<2029 then 12 else if y=2029 then 3 else 0

inductive LossReason where
 | sold | stolen | casualty (uneconomicToRebuild : Bool)
 deriving Repr, ToJson, FromJson

structure EndEvent where
 date : Date
 event : LossReason
 usedAgainInPeriod : Bool
 deriving Repr, ToJson, FromJson

def qualifyingLoss (l : EndEvent) :=
 !l.usedAgainInPeriod && match l.event with
   | .casualty severe => severe
   | _ => true

structure TaxPeriod where
 firstUSPublicHighwayUse : Date
 loss : Option EndEvent := none
 deriving Repr, ToJson, FromJson

def inHighwayPeriod (d : Date) :=
 d.valid && d.year > 0 && d.stamp < 20291001

def calendarConsistent (p : TaxPeriod) :=
 let d := p.firstUSPublicHighwayUse
 inHighwayPeriod d && p.loss.all (fun l => inHighwayPeriod l.date &&
   d.stamp ≤ l.date.stamp && julyYear l.date == julyYear d)

def ownedMonths (p : TaxPeriod) :=
 let d := p.firstUSPublicHighwayUse
 let regular := monthsAvailable (julyYear d)
 let last := match p.loss with
   | some l => if qualifyingLoss l then min regular (sinceJuly l.date+1) else regular
   | none => regular
 last - sinceJuly d

def highwayPeriod (p : TaxPeriod) : Option (Nat × Nat) :=
 if calendarConsistent p then some (julyYear p.firstUSPublicHighwayUse,ownedMonths p) else none

theorem taxable_months (p : TaxPeriod) (r : Option (Nat × Nat)) :
 some (highwayPeriod p)=some r ↔
  (if calendarConsistent p then
    r=some (julyYear p.firstUSPublicHighwayUse,
      (if p.loss.any qualifyingLoss
       then min (monthsAvailable (julyYear p.firstUSPublicHighwayUse))
         ((p.loss.map (fun l => sinceJuly l.date+1)).getD 0)
       else monthsAvailable (julyYear p.firstUSPublicHighwayUse)) -
         sinceJuly p.firstUSPublicHighwayUse) else r=none) := by
 cases h : p.loss <;> simp [highwayPeriod,ownedMonths,h] <;> grind

theorem last_quarter (p : TaxPeriod) (finalPeriod : julyYear p.firstUSPublicHighwayUse=2029) :
 ownedMonths p ≤ 3 := by
 cases h : p.loss <;> simp [ownedMonths,monthsAvailable,finalPeriod,h] <;> grind

structure RoadWeight where
 highwayMotorVehicle : Bool
 equippedVehicle : Nat
 customarilyUsedOrEquippedToTow : Bool
 equippedTrailer : Nat
 combinedMaximumCustomaryLoad : Nat
 deriving Repr, ToJson, FromJson

def measuredTrailer (x : RoadWeight) :=
 if x.customarilyUsedOrEquippedToTow then x.equippedTrailer else 0

def taxableWeight (x : RoadWeight) : Option Nat :=
 if x.highwayMotorVehicle then some (x.equippedVehicle+measuredTrailer x+x.combinedMaximumCustomaryLoad)
 else none

theorem fully_equipped (x : RoadWeight) (p : Option Nat) :
 some (taxableWeight x)=some p ↔
  (if x.highwayMotorVehicle then
    p=some (x.equippedVehicle+x.combinedMaximumCustomaryLoad+
               if x.customarilyUsedOrEquippedToTow then x.equippedTrailer else 0)
   else p=none) := by
 simp [taxableWeight,measuredTrailer];grind

def carried : RoadWeight := ⟨true,18000,true,14500,46500⟩
def octoberLoss (wrecked : Bool) : TaxPeriod :=
 ⟨⟨2025,8,31⟩,some ⟨⟨2025,10,1⟩,.casualty wrecked,false⟩⟩
end TaxLaw.RetailTransactionsLaw
