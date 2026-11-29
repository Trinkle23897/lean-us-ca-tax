import TaxLaw.CompulsoryTransfers
namespace TaxLaw.ReplacementLaw
open Lean
open Disposition (Conversion Bought)
open California (Date)
/-- Start with the first gain YEAR, not the day on which cash
    was received. Extension means agency action already granted. -/
def ordinary (ca : Bool) (x : Conversion) (stock : Bool) :=
 if x.disasterHomeOrContents || Disposition.assistedWeather x.reason then 4
 else if Disposition.taking x.reason && x.productiveOrInvestmentRealNotForSale && !stock &&
       (!ca || x.disposed.stamp>19761231) then 3 else 2
theorem periods_coincide (ca : Bool) (x : Conversion) (b : Bought) :
 Disposition.replacementYears ca (Disposition.boughtUnder x b)=ordinary ca x b.stock := by
 cases k:b.stock <;>
   simp [Disposition.replacementYears,Disposition.boughtUnder,Disposition.condemned,ordinary,k]
 grind
def finish (ca : Bool) (x : Conversion) (stock : Bool) :=
 ISO.afterMonths x.firstGainYearCloses (ordinary ca x stock*12)
def modern (ca : Bool) (x : Conversion) :=
 covered ca x && Disposition.involuntary x.reason &&
   (!ca || x.disposed.stamp≥19530101) && x.earliestThreat.all (fun d=>d.valid && Disposition.taking x.reason) &&
   x.firstGainYearCloses.valid && x.disposed.stamp≤x.firstGainYearCloses.stamp && x.laterDateGranted.all (·.valid)
def span (ca : Bool) (p : Conversion × Bought) :=
 if modern ca p.1 && (finish ca p.1 p.2.stock).valid then
    some (Disposition.conversionWindow ca (Disposition.boughtUnder p.1 p.2)) else none
def opened (p : Conversion) := min p.disposed.stamp (p.earliestThreat.getD p.disposed).stamp
def ended (p : Conversion) (d : Date) := max d.stamp (p.laterDateGranted.getD d).stamp
theorem start_and_end (ca : Bool) (q : Conversion × Bought) (v : Nat × Nat) :
 span ca q=some v ↔ modern ca q.1 ∧ (finish ca q.1 q.2.stock).valid ∧
    v.1=opened q.1 ∧ v.2=ended q.1 (finish ca q.1 q.2.stock) := by
 rcases q with ⟨x,b⟩;rcases v with ⟨s,e⟩
 simp only [span,Disposition.conversionWindow,periods_coincide]
 cases k:b.stock <;>simp [Disposition.boughtUnder,opened,ended,finish,k] <;>grind
def points (p : Bought) :=
 p.costBasisPurchasedToReplace ∧
 (p.stock → 800000≤p.votePPM ∧ 800000≤p.nonvotingCountPPM) ∧ ¬blocked p.parties
def purchased (ca : Bool) (q : Conversion × Bought) :=
 if ready q.2 && (span ca q).isSome then some (Disposition.costEligible ca q.1 q.2) else none
def Timely (ca : Bool) (x : Conversion) (b : Bought) :=
 points b ∧ equivalentAsset ca x b ∧
 opened x≤b.date.stamp ∧ b.date.stamp≤ended x (finish ca x b.stock) ∧
 (b.date.stamp<x.disposed.stamp → b.heldAtDisposition)
theorem replacement_test (ca : Bool) (q : Conversion × Bought) (v : Bool) :
 purchased ca q=some v ↔ ready q.2 ∧ (span ca q).isSome ∧ (v=true ↔ Timely ca q.1 q.2) := by
 rcases q with ⟨x,b⟩
 have use:=permitted_uses ca x b
 have bar:=relation_bar b.parties
 cases e:span ca (x,b)
 · simp [purchased,e]
 · rename_i w
   obtain ⟨m,g,h,k⟩:=(start_and_end ..).mp e
   have r:Disposition.conversionWindow ca (Disposition.boughtUnder x b)=w:= by
      unfold span at e;split at e <;>cases e;rfl
   cases v <;>simp [purchased,e,Disposition.costEligible,r,h,k,Disposition.control80,Timely,points,←use,←bar] <;>grind
def corporateLand (stock : Bool) : Conversion × Bought :=
 let q:=Rebuilding.ranch stock true
 (Rebuilding.takingLand true q,Rebuilding.vehicle q)
end TaxLaw.ReplacementLaw
