import TaxLaw.RolloverOnBothReturns
namespace TaxLaw.StockExclusionLaw
open Lean
def ticket (x : Reinvest) (r : Rolled) := inputs x r.originalQSBS r.replacementQSBS

theorem qualified_cost (x : Reinvest) (s old : Bool) (h : prerequisites x) :
 pricesKnown (inputs x old s) ∧
 deferred false (inputs x old s)=some (expectation x old s).postponed ∧
 deferred true (inputs x old s)=some 0 := by
 have a : x.original.sold.valid ∧ x.next.day.valid := by simp only [prerequisites,Bool.and_eq_true] at h;grind
 let v:=inputs x old s
 have k : pricesKnown v:=by simp [v,inputs,pricesKnown,details,a]
 have b : x.original.gain≤(details x s).amountRealized:=by simp [details]
 have d : Assets.deferred v=(expectation x old s).postponed:=Assets.resident_roll (details x s) old b
 refine ⟨k,?_,?_⟩
 · change deferred false v=_
   have g:v.date.valid ∧ v.gain≤v.realized:= ⟨a.1,b⟩
   have z: ¬claims false v → Assets.deferred v=0:=by
     simp [claims,Assets.deferred,Assets.participates];grind
   rw [←d]; simp [deferred,g,k];grind
 · simp [deferred,claims,inputs,details,a.1]

def TwoBooks (x : Reinvest) (r : Rolled) :=
 let u:=r.comparison
 let i:=ticket x r
 deferred false i=some u.postponed ∧ deferred true i=some 0 ∧
 inOrder i=some u.bases ∧ (u.bases.map Roll.LotBasis.deferred).sum=u.postponed ∧
 u.federalGain+u.postponed=u.californiaGain ∧
 (∀ b∈u.bases,b.federalBasis+b.deferred=b.stateBasis) ∧
 r.owner.california.worldAGI-r.owner.federal.line.agi=u.postponed ∧
 investment (simple8960 x.wages u.federalGain)=(u.federalGain,r.owner.federal.line.niit)
theorem tax_now_and_basis (x : Reinvest) (r : Rolled) (h : reinvest x=.ok r) : TwoBooks x r := by
 obtain ⟨t,_,_,f,_,g⟩:=(reinvested ..).mp h
 obtain ⟨k,u,v⟩:=qualified_cost x r.replacementQSBS r.originalQSBS t
 have b : x.original.gain≤(details x r.replacementQSBS).amountRealized:=by simp [details]
 have a:=Roll.both_books (details x r.replacementQSBS) r.originalQSBS b
 change (expectation ..).californiaGain = (expectation ..).federalGain + (expectation ..).postponed ∧
   ((expectation ..).bases.map Roll.LotBasis.deferred).sum = (expectation ..).postponed at a
 rw [←f] at a u
 have bases : inOrder (ticket x r)=some r.comparison.bases:=by
   simp only [inOrder,ticket,k,u,Bool.true_and]
   rw [f];rfl
 have w:=((buyer_bases _ _).mp bases).2.2.2
 obtain ⟨_,_,_,_,l⟩:=w
 simp only [consistent,checked,Bool.and_eq_true,beq_iff_eq] at g
 refine ⟨u,v,bases,a.2,a.1.symm,l,?_,?_⟩
 · omega
 · rw [g.1.2,investment_only]

set_option synthInstance.maxSize 10000 in
set_option maxRecDepth 32000 in
set_option maxHeartbeats 6500000 in
theorem one_day_for_reinvestment :
 newRound 4=some (0,[(180000,180000)],310000,310000,4180,55047,9,24729) ∧
 newRound 5=some (140000,[(40000,180000)],170000,310000,0,29867,153,24585) := by decide +kernel
end TaxLaw.StockExclusionLaw
