import TaxLaw.SoldTogether
namespace TaxLaw.ReplacementLaw
open Lean
open California (Date)
open Disposition (FarmSale FarmEvent Payment)
local instance : ToJson (Fin 5) := ⟨fun x=>toJson x.val⟩
local instance : FromJson (Fin 5) := ⟨fun x=>do
 let n:Nat ← fromJson? x
 if h:n<5 then return ⟨n,h⟩ else throw "Number of due dates reached must be 0 through 4."⟩
deriving instance Repr,ToJson,FromJson for FarmEvent,FarmSale
deriving instance Repr,ToJson for Payment
structure Acreage where
 voterOnOwnReturn : Bool
 passThrough : Bool
 directOrIndirectOwner : Bool
 locatedInUS : Bool
 farm2032e : Bool
 substantiallyAllTenYearsUsedOrLeasedToQualifiedFarmerForFarming : Bool
 enforceableFarmOnly : Bool
 firstDayNonFarmUseAllowed : Date
 qualifiedIndividualActive1308 : Bool
 electedGain : Nat
 saleOrExchange : Date
 periodBegins : Date
 periodEnds : Date
 filed1062 : Date
 dueUnextended : Date
 dueWithExtensions : Date
 suppliedScheduleAndRestriction : Bool
 regularTax : Nat
 subpartsABD : Nat
 recomputedRegularExcludingGain : Nat
 recomputedABD : Nat
 deriving Repr,ToJson,FromJson
def f1062 (p : Acreage) : FarmSale :=
 ⟨p.periodBegins.stamp,p.electedGain,p.locatedInUS,
  p.farm2032e && p.substantiallyAllTenYearsUsedOrLeasedToQualifiedFarmerForFarming &&
    (!p.passThrough || p.directOrIndirectOwner),
  p.enforceableFarmOnly && (ISO.afterMonths p.saleOrExchange 120).stamp≤p.firstDayNonFarmUseAllowed.stamp,
  p.qualifiedIndividualActive1308,p.voterOnOwnReturn && p.filed1062.stamp≤p.dueWithExtensions.stamp,
  p.regularTax-p.subpartsABD,p.recomputedRegularExcludingGain-p.recomputedABD⟩
def farmData (p : Acreage) :=
 [p.periodBegins,p.periodEnds,p.saleOrExchange,p.filed1062,p.dueUnextended,p.dueWithExtensions,
   ISO.afterMonths p.saleOrExchange 120,p.firstDayNonFarmUseAllowed].all Date.valid && p.periodBegins.valid2025 &&
 p.periodBegins.stamp≤p.saleOrExchange.stamp && p.saleOrExchange.stamp≤p.periodEnds.stamp &&
 p.periodEnds.stamp≤p.filed1062.stamp && p.periodEnds.stamp<p.dueUnextended.stamp &&
 p.dueUnextended.stamp≤p.dueWithExtensions.stamp && p.subpartsABD≤p.regularTax
def Eleven (p : Acreage) :=
 p.electedGain>0 ∧ p.periodBegins.stamp>20250704 ∧ p.qualifiedIndividualActive1308 ∧ p.locatedInUS ∧
 p.farm2032e ∧ p.substantiallyAllTenYearsUsedOrLeasedToQualifiedFarmerForFarming ∧
 (p.passThrough → p.directOrIndirectOwner) ∧ p.voterOnOwnReturn ∧
 p.enforceableFarmOnly ∧ p.firstDayNonFarmUseAllowed.stamp≥(ISO.afterMonths p.saleOrExchange 120).stamp ∧
 p.filed1062.stamp≤p.dueWithExtensions.stamp
theorem eligible_owner_only (p : Acreage) : Disposition.eligibleFarm (f1062 p) ↔ Eleven p:=by
 simp [Disposition.eligibleFarm,f1062,Eleven];grind
structure Installments where
 eachOfFourCents : Nat
 firstDue : Date
 calendarOfOtherThree : String
 caAllowsElection : Bool
 deriving Repr,ToJson,DecidableEq
/-- IRS Form 1062, lines 5,13,14,15. Input tax and credits in
    dollars. Election deadline with extension, payment without. -/
def payOnTime (p : Acreage) : Option (Option Installments) :=
 if !farmData p then none
 else if !Disposition.eligibleFarm (f1062 p) then some none
 else if !p.suppliedScheduleAndRestriction then none
 else some (some ⟨25*((f1062 p).netRegularWith-(f1062 p).netRegularExcludingGain),
                   p.dueUnextended,"next three unextended return dates",false⟩)
def NetLiability (p : Acreage) :=
 p.regularTax-p.subpartsABD-(p.recomputedRegularExcludingGain-min p.recomputedABD p.recomputedRegularExcludingGain)
theorem preserves_total_tax (p : Acreage) (v : Option Installments) :
 payOnTime p=some v ↔ farmData p ∧ (v.isSome ↔ Eleven p) ∧
  (∀ a,v=some a → p.suppliedScheduleAndRestriction ∧ 4*a.eachOfFourCents=100*NetLiability p ∧
       a.firstDue=p.dueUnextended ∧ a.calendarOfOtherThree="next three unextended return dates" ∧ a.caAllowsElection=false) := by
 have g:(f1062 p).netRegularWith-(f1062 p).netRegularExcludingGain=NetLiability p:=by
    simp [f1062,NetLiability];omega
 rw [←eligible_owner_only]
 cases v with
 | none=>simp [payOnTime]
 | some a=> cases a; simp [payOnTime,g];grind
def fieldSale (day : Nat) : Acreage :=
 ⟨true,false,false,true,true,true,true,⟨2035,11,1⟩,true,60000,⟨2025,11,1⟩,⟨2025,7,day⟩,
  ⟨2025,12,31⟩,⟨2026,10,10⟩,⟨2026,4,15⟩,⟨2026,10,15⟩,true,42000,1800,29400,1950⟩
end TaxLaw.ReplacementLaw
