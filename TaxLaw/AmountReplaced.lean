import TaxLaw.ReplacementPeriods
namespace TaxLaw.ReplacementLaw
open Lean
open Disposition (MoneyEvent ReplacementResult Bought)
def scope (ca : Bool) (x : MoneyEvent) :=
 modern ca x.event && x.gain≤x.totalRealized &&
   x.buys.all (fun p=>ready p && (finish ca x.event p.stock).valid)
def proceeds (ca : Bool) (x : MoneyEvent) :=
 if scope ca x then some (Disposition.moneyTerms ca x) else none
def prices (ca : Bool) (x : MoneyEvent) :=
 x.buys.map (fun p=>if purchased ca (x.event,p)==some true then p.totalEligibleCost else 0)
theorem match_prices (ca : Bool) (x : MoneyEvent) (s : scope ca x) :
 prices ca x=(Disposition.moneyTerms ca x).acceptedCosts := by
 simp only [scope,Bool.and_eq_true,List.all_eq_true] at s
 unfold prices
 apply List.map_congr_left
 intro a h
 obtain ⟨u,v⟩:=s.2 a h
 simp [purchased,span,s.1.1,u,v]
def Postponed (ca : Bool) (x : MoneyEvent) (v : ReplacementResult) :=
 scope ca x ∧ v.acceptedCosts=prices ca x ∧
 v.recognized=(if x.elected then min x.gain (x.totalRealized-v.acceptedCosts.sum) else x.gain) ∧
 v.recognized+v.deferred=x.gain ∧ v.deferred≤v.acceptedCosts.sum
theorem all_gain_years (ca : Bool) (x : MoneyEvent) (v : ReplacementResult) :
 proceeds ca x=some v ↔ Postponed ca x v := by
 by_cases t:scope ca x
 · have h:=match_prices ca x t
   have p:x.gain≤x.totalRealized:=by simp [scope] at t;grind
   rcases v with ⟨r,d,b⟩
   simp [proceeds,Postponed,t,h,Disposition.moneyTerms,Roll.postpone]
   grind
 · simp [proceeds,Postponed,t]

structure Early where
 disposed : California.Date
 compulsoryCash : Bool
 realizedByYear : List Nat
 gain : Nat
 promptlySpentInGoodFaithAsRequired : Bool
 similarOrControlOrReplacementFund : Nat
 deriving Repr,ToJson,FromJson
def earlySpend (f : Early) :=
 if f.promptlySpentInGoodFaithAsRequired then f.similarOrControlOrReplacementFund else 0
def before1953 (p : Early) :=
 if p.disposed.valid && p.disposed.stamp<19530101 && p.compulsoryCash && p.gain≤p.realizedByYear.sum
    then some (min p.gain (p.realizedByYear.sum-earlySpend p)) else none
theorem no_separate_year_limit (f : Early) (v : Nat) :
 before1953 f=some v ↔ f.disposed.valid ∧ f.disposed.stamp<19530101 ∧ f.compulsoryCash ∧
    f.gain≤f.realizedByYear.sum ∧ v≤f.gain ∧
    (v=0 ↔ f.gain=0 ∨ f.realizedByYear.sum≤earlySpend f) ∧
    v+Roll.postpone f.gain f.realizedByYear.sum (earlySpend f)=f.gain := by
 simp [before1953,Roll.postpone];grind
def landCompensation (stock : Bool) := Rebuilding.payment true (Rebuilding.ranch stock true)
end TaxLaw.ReplacementLaw
