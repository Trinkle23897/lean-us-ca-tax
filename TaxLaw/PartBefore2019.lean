import TaxLaw.QualifiedBusinessInZone
namespace TaxLaw.StockExclusionLaw
open Lean
open Conditional (Tenant)
open California (Date)
/-- The special rate only applies to the attributable part of
    the gain otherwise eligible at 50%. A validated map of the
    historical zone and of the periods covered is required. -/
inductive Covered where
 | never
 | substantiallyAll
 | ceasedAfterFive (gainIfSoldWhenStopped : Nat)
 deriving Repr,FromJson,ToJson
structure ZoneHolder where
 first : Date
 disposed : Date
 confirmedAfterIssuerLimit : Nat
 allocatedOnOrBefore2018 : Nat
 belongsToDC : Bool
 history : Covered
 qualifyingYears : List Tenant
 zoneAttributionAndPeriodsProven : Bool
 deriving Repr,FromJson,ToJson
def couldBeZone (x : ZoneHolder) :=
 let s:=x.first.stamp
 s>20001221 && s≤20090217 && !x.belongsToDC
def portion (x : ZoneHolder) :=
 if !couldBeZone x then 0 else
 match x.history with
 | .never=>0
 | .substantiallyAll=>x.allocatedOnOrBefore2018
 | .ceasedAfterFive g=>min x.allocatedOnOrBefore2018 g
def corporateYears (x : ZoneHolder) :=
 !x.qualifyingYears.isEmpty && x.qualifyingYears.all fun y=>
      (match y.kind with | .corporation=>true | _=>false) && zoneEntity y==some true
def supportedZone (x : ZoneHolder) :=
 x.first.valid && x.disposed.valid2025 && x.first.stamp>19930810 && x.first.stamp≤20090217 &&
 !(x.first.month==2 && x.first.day==29) && x.disposed.stamp>x.first.stamp+50000 &&
 x.allocatedOnOrBefore2018≤x.confirmedAfterIssuerLimit && x.zoneAttributionAndPeriodsProven &&
 (portion x==0 || corporateYears x)

/-- Whole-dollar convention. The eligible portion on both sides of
    the date is assumed determined after the issuer cap. -/
structure ZonePart where
 atSixty : Nat
 excluded : Nat
 notExcludedWithinLimit : Nat
 preference : Nat
 deriving DecidableEq,Repr,ToJson
def combine (u z : Nat) : ZonePart :=
 let e:=(50*(u-z)+60*z+50)/100
 ⟨z,e,u-e,(7*e+50)/100⟩
def rateInZone (q : ZoneHolder) :=
 if supportedZone q then some (combine q.confirmedAfterIssuerLimit (portion q)) else none
def AdditionalExclusion (x : ZoneHolder) (v : ZonePart) :=
 supportedZone x ∧ v.atSixty=portion x ∧
 v.atSixty≤x.allocatedOnOrBefore2018 ∧
 (v.atSixty>0 → 20001221<x.first.stamp ∧ ¬x.belongsToDC ∧ corporateYears x) ∧
 v.excluded=(5*x.confirmedAfterIssuerLimit+v.atSixty+5)/10 ∧
 v.excluded+v.notExcludedWithinLimit=x.confirmedAfterIssuerLimit ∧
 v.preference=(v.excluded*7+50)/100

theorem only_earlier_portion (x : ZoneHolder) (v : ZonePart) :
 rateInZone x=some v ↔ AdditionalExclusion x v := by
 have a:portion x≤x.allocatedOnOrBefore2018:=by
   cases k:x.history <;>simp [portion,k] <;>grind
 by_cases h:supportedZone x
 · have b:x.allocatedOnOrBefore2018≤x.confirmedAfterIssuerLimit ∧ (portion x>0→corporateYears x):=by
     simp [supportedZone] at h;grind
   have t:portion x>0→20001221<x.first.stamp ∧ ¬x.belongsToDC ∧ corporateYears x := by
     by_cases c:couldBeZone x
     · simp [couldBeZone] at c;grind
     · simp [portion,c]
   rcases v with ⟨z,e,n,p⟩
   simp [rateInZone,AdditionalExclusion,combine,h]
   grind
 · simp [rateInZone,AdditionalExclusion,h]
def zoneShare (stop : Bool) : ZoneHolder :=
 ⟨⟨2004,6,12⟩,⟨2025,6,2⟩,100000,60000,false,if stop then .ceasedAfterFive 40000 else .substantiallyAll,
   [zoneCorporation],true⟩
theorem time_and_cessation :
 rateInZone (zoneShare true)=some ⟨40000,54000,46000,3780⟩ ∧
 rateInZone (zoneShare false)=some ⟨60000,56000,44000,3920⟩ ∧
 rateInZone {zoneShare true with belongsToDC:=true}=some ⟨0,50000,50000,3500⟩ := by decide +kernel
end TaxLaw.StockExclusionLaw
