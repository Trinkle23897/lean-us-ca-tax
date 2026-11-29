import TaxLaw.StockAtRisk
namespace TaxLaw.DamageLaw
open Lean
open Casualty
theorem one_asset (ca : Bool) (x : UnitLoss) (v : Nat) :
 some (measured ca x)=some v ↔
 let b:=min x.declineInFairMarketValue (if ca then x.adjustedCABasis else x.adjustedFedBasis)
 let c:=x.paidOrExpectedCompensation+x.coveredPortionLostThroughUntimelyClaim
 if x.estateTaxLossClaimed ∨ b≤c then v=0 else v+c=b := by
 simp [measured];grind
def lossBucket (ca : Bool) (x : Loss) := accumulate ca {} x
theorem one_event (ca : Bool) (x : Loss) (v : Totals) :
 some (lossBucket ca x)=some v ↔
 let net:=amount ca x
 if previous ca x then v=⟨net,0,0,0⟩
 else if ca then v=⟨0,0,net-100,0⟩
 else if x.federalAttribution=.notFederal then v=⟨0,net-100,0,0⟩
 else if qualified x then v=⟨0,0,0,net-500⟩ else v=⟨0,0,net-100,0⟩ := by
 have z:x.federalAttribution=.notFederal → qualified x=false:=by intro h;simp [qualified,h]
 cases ca <;>simp [lossBucket,accumulate,afterPerEvent] <;>grind
-- 2025. Spouses on a joint return form one unit, combining their
-- assets in each event. Distinct events have distinct subtractions.
structure YearNet where
 groupedEvents : List Loss
 recognizedPersonalInvoluntaryGainsBothIfJoint : Nat
 adjustedIncomeBothIfJoint : Nat
 deriving Repr,FromJson,ToJson
def thisUnit (ca : Bool) (x : YearNet) :=
 allowance (x.groupedEvents.foldl (accumulate ca) {}) x.recognizedPersonalInvoluntaryGainsBothIfJoint x.adjustedIncomeBothIfJoint
def AfterGains (ca : Bool) (x : YearNet) (v : Allowed) : Prop :=
 let t:=v.totals
 let g:=x.recognizedPersonalInvoluntaryGainsBothIfJoint
 let gross:=t.ordinaryLoss+t.specialLoss+t.offsetsOnly
 t=x.groupedEvents.foldl (accumulate ca) {} ∧
 v.lossesAgainstGains=min g gross ∧ v.excessGain+v.lossesAgainstGains=g ∧
 (v.taxableAsCapital ↔ v.excessGain>0) ∧
 v.usableEitherElection=t.specialLoss-(g-min g t.offsetsOnly) ∧
 v.additionalIfItemizing=t.ordinaryLoss-((g-t.offsetsOnly)-t.specialLoss)-((x.adjustedIncomeBothIfJoint+5)/10)
theorem personal_gains_first (ca : Bool) (x : YearNet) (v : Allowed) :
 some (thisUnit ca x)=some v ↔ AfterGains ca x v := by
 cases v
 simp only [thisUnit,allowance,Option.some.injEq,AfterGains]
 grind
def trustIncome (x : Int × Nat) := x.1-(x.2:Int)
theorem administration_paid (x : Int × Nat) (v : Int) :
 some (trustIncome x)=some v ↔ v+x.2=x.1 := by simp [trustIncome];omega
def majorLoss : Loss := ⟨101,⟨2025,1,8⟩,.stafford401MajorInArea ⟨2025,1,7⟩,true,true,false,false,
 [⟨90000,78000,100000,20000,0,false⟩,⟨4000,4000,3000,0,0,false⟩]⟩
def mixedYear (gains : Nat) : YearNet :=
 let first:={majorLoss with identifier:=102,federalAttribution:=.notFederal,inPresidentDesignatedArea:=false,
                            assets:=[⟨58000,58000,50100,30000,0,false⟩]}
 ⟨[majorLoss,first],gains,100000⟩
end TaxLaw.DamageLaw
