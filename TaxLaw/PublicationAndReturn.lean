import TaxLaw.StateLineForLand
import TaxLaw.InheritanceRules
namespace TaxLaw.ExchangeGainLaw
open Lean
set_option maxRecDepth 36000 in
set_option synthInstance.maxSize 12000 in
set_option maxHeartbeats 5000000 in
theorem investment_land_cases :
 totals (texas 100000)=some (20000,15000,15000,856,23,12055,758,.finalStatement) ∧
 totals (texas 86000)=some (6000,6000,6000,398,11,9955,262,.finalStatement) ∧
 totals nevada=some (50000,40000,40000,1756,47,16555,2412,.none) ∧
 totals (kansas 2)=some (40000,40000,66000,3138,84,15055,3801,.none) ∧
 totals (kansas 3)=some (40000,28000,54000,2568,69,15055,3109,.none) := by decide +kernel

def finalPrice (x : Follow) : RealLaw.SellerValue :=
 ⟨x.netResalePrice,(oldBook x).replacementBasis,(oldBook x).replacementBasis⟩
def OnReturn (q : Follow) (r : Outcome) :=
 let s:=r.owner.california
 let f:=r.owner.federal.line
 let y:=yearSources q r.daysResident
 same q.qualifiedExchange=some true ∧ (fields q.money 0).disposition=r.previous ∧
 r.previous.recognized+r.domesticGain=r.previous.realized+q.netResalePrice-q.money.newValue ∧
 RealLaw.realized (finalPrice q)=some (r.domesticGain:Int) ∧
 report (recordProperty (sites q))=some (r.reportThisYear,false) ∧
 sourcedSale (sites q)=some r.taxedHere ∧
 f.agi=grossPay q+r.domesticGain ∧ s.worldAGI=f.agi ∧ s.source.agi=herePay q+r.taxedHere ∧
 r.owner.netTax=f.netTax+s.netTax ∧
 (r.daysResident≠365 →
    column .california y=some s.source.agi ∧ column .totalAdjusted y=some s.worldAGI ∧
    column .totalTaxable y=some s.worldTaxable ∧ allowable y=some s.source.deduction ∧
    ∃ e,limitClaim (prorateCredit q r.daysResident r.owner)=some (some e) ∧
        min (e:Int) s.source.regular=s.exemptionCredit)
theorem published_effects (q : Follow) (r : Outcome) (ok : Reported q r) : OnReturn q r := by
 obtain ⟨_,b,k,j,d⟩:=ok
 have w:=share_of_realty q r.daysResident b
 have b':bothReturns q:=by simp only [consistent,Bool.and_eq_true] at b;exact b.1.2
 have eq:=dollars_across_years q b'
 have s:same q.qualifiedExchange=some true ∧ (oldBook q).replacementBasis≤q.netResalePrice:=by
   simp only [bothReturns,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at b';grind
 obtain ⟨a,_,g⟩:=Personal.selected_return _ _ k
 have bal:=Personal.net_balance (prepare q r.daysResident) a
 rw [g] at bal
 have raw:RealLaw.realized (finalPrice q)=some (gain q:Int):=by
   apply (RealLaw.subtract_basis ..).mpr
   simp [finalPrice,gain,sites];omega
 simp only [comparisons,StockExclusionLaw.checked,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at j
 have roll: (fields q.money 0).disposition=oldBook q:=by simp [fields,oldBook]
 rw [d]
 simp only [OnReturn,formed]
 refine ⟨s.1,roll,eq,raw,close_statement _,(two_places ..).mpr w.1,?_,?_,?_,bal,?_⟩
 · exact j.1.1.1.1.1
 · exact j.1.1.1.1.2.trans j.1.1.1.1.1.symm
 · exact j.1.2.trans w.2.1
 · intro nr
   rcases j.2.resolve_left nr with ⟨⟨t,v⟩,u⟩
   refine ⟨?_,?_,t,v,?_⟩
   · simp [column,w.2.2.2 nr,j.1.2]
   · simp [column,w.2.2.2 nr,w.2.2.1,j.1.1.1.1.2]
   · simpa [beforeLimit,Option.map_eq_some_iff,Option.bind_eq_some_iff] using u
end TaxLaw.ExchangeGainLaw
