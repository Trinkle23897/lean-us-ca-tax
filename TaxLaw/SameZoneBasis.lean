import TaxLaw.UsingZoneAssets
import TaxLaw.FiveEarlierLosses
namespace TaxLaw.StockExclusionLaw
open Lean
open California (Date)
open Elections (SwapZone)
deriving instance Repr,ToJson,FromJson for SwapZone
def oldSale (q : SwapZone) :=
 if q.gain≤q.proceeds && q.previouslyUsed≤q.newCost then
   let n:=Elections.zoneRecognized q
   some (n,q.gain-n) else none
theorem one_year_actual (q : SwapZone) (v : Nat × Nat) :
 oldSale q=some v ↔ q.gain≤q.proceeds ∧ q.previouslyUsed≤q.newCost ∧
   v.1+v.2=q.gain ∧
   v.2=(if q.beginYear≤2020 ∧ q.electedSameEligibleZoneAsset ∧ q.heldOverYearWithout1223 ∧
           q.noOrdinaryOrNonintegralRealOrIntangible ∧ q.daysAfterSale≤59
         then Roll.postpone q.gain q.proceeds (q.newCost-q.previouslyUsed) else 0) := by
 cases v; simp [oldSale,Elections.zoneRecognized,Elections.zoneRollover,Roll.postpone];grind

/-- Cut-offs substituted into former §1400F. Tests the acquisition
    period only. Election sunset is a different date. -/
def acquiredInZone (q : Date) :=
 if q.valid then some (decide (20001221<q.stamp ∧ q.stamp<20260101)) else none
theorem two_dates_substituted (q : Date) (v : Bool) :
 acquiredInZone q=some v ↔ q.valid ∧ (v=true ↔ 20001221<q.stamp ∧ q.stamp<20260101) := by
 cases v <;>simp [acquiredInZone] <;>grind

/-- Already verified total §1397B deferral. Supply unused
    eligible cost-basis acquisitions, in chronological order.
    Basis reduction under this section does NOT affect §1202. -/
def assigned (x : Nat × List Nat) :=
 let used:=x.1
 if used>x.2.sum then none
 else some (AssetCharacterLaw.exhaust used x.2,x.2)
theorem unchanged_for_1202 (x : Nat × List Nat) (v : List Nat × List Nat) :
 assigned x=some v ↔ v.2=x.2 ∧ v.1=AssetCharacterLaw.exhaust x.1 x.2 ∧
    v.1.length=v.2.length ∧ v.1.sum+x.1=v.2.sum := by
 have h:=AssetCharacterLaw.losses_left x.2 x.1
 cases v;simp [assigned];grind
def zoneReplacement (y : Nat) : SwapZone :=
 ⟨y,true,true,true,59,100000,60000,92000,5000⟩
end TaxLaw.StockExclusionLaw
