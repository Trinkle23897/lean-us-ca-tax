import TaxLaw.TwoCompanyBooks
namespace TaxLaw.BarrierLaw
open Lean
-- The $ amount in §707(c) is not covered by the change to
-- §707(a)(2). For all declared income and apportionment inputs
-- both versions and the CA sourcing rule give the same amount.
def NonresidentPosting (x : AwayPartner) (v : PartnerResult) :=
 BothPartnerTaxes x v ∧
 Gives .older (.paid x.pay) (.paid v.fixed) ∧ Gives .deal (.paid x.pay) (.paid v.fixed) ∧
 Gives .subK (.paid x.pay) (.paid v.fixed) ∧ Gives .away (.paid x.pay) (.paid v.fixed) ∧
 Gives .payroll (.rate (twoBases x.wages (selfPaid x))) (.rate v.exactSE) ∧
 v.owner.california.source.agi+v.allocatedDeduction=(x.wagesSourcedHere:Int)+v.fixed.californiaSourceForNonresident ∧
 v.owner.federal.line.agi+halfPaid x=(x.wages:Int)+x.pay.fixedRegardlessOfIncome ∧
 v.owner.netTax=v.owner.federal.line.netTax+v.owner.california.netTax
theorem samePay (x : AwayPartner) (v : PartnerResult) (ok : partnerTax x=.ok v) : NonresidentPosting x v:=by
 have all:=(net_from_partnership ..).mp ok
 obtain ⟨_,k,s,d,_,e⟩:=(net_from_partnership ..).mp ok
 have m:=(before_capitalization ..).mpr k
 have n:=(wages_first ..).mpr s
 have a:=k.2.2.2.1
 simp only [postedPartner,Bool.and_eq_true,beq_iff_eq] at e
 refine ⟨all,?_,?_,?_,?_,?_,by omega,by omega,e.2⟩
 · rw [entered];exact liftRule _ m
 · rw [entered];exact liftRule _ m
 · rw [entered];exact liftRule _ m
 · rw [entered];exact liftRule _ m
 · rw [entered];exact liftRule _ n
def OlderTerms (q : Deal) :=
 Code.older.words[4]?=some "Under regulations prescribed by the Secretary—" ∧
 Code.deal.words[1]?=some "Except as provided by the Secretary—" ∧
 ∀ k, (Gives .deal (.fee q) (.fee k) ↔ Gives .older (.earlier q) (.earlier k)) ∧
      (Gives .subK (.fee q) (.fee k) ↔ Gives .deal (.fee q) (.fee k))
theorem beforeOrOn (q : Deal) (d : q.dayOfPerformanceOrTransfer.stamp≤20250704) : OlderTerms q:=by
 refine ⟨rfl,rfl,?_⟩
 intro k
 simp only [entered]
 change ((paymentsNow false q).map Reply.fee = some (Reply.fee k) ↔
   (contemporaneous q).map Reply.earlier = some (Reply.earlier k)) ∧
    ((paymentsNow true q).map Reply.fee = some (Reply.fee k) ↔
     (paymentsNow false q).map Reply.fee = some (Reply.fee k))
 simp [paymentsNow,contemporaneous,d,Option.map_eq_some_iff]
end TaxLaw.BarrierLaw
