import TaxLaw.TaxOnGoods
namespace TaxLaw.GoodsLaw
open Lean
def shopperCodes := accountCodes ++ [Code.purchases,.acceptable,.incomeReturn]
def Cleared (x : Shopper) (v : Combined) :=
   let r := v.form
   ChargedUnder x.onlyItem v.merchant ∧ Joined x v ∧
   Gives .purchases (.registration (yearFacts v.merchant)) (.registration none) ∧
   (0 < r.reported → ∀ paid, Gives .acceptable (.election (plan x v paid)) (.election (status x v paid))) ∧
    r.sheet.actualNetCents = v.merchant.sellerAndBuyer.buyerUseOutstanding ∧
    r.netTaxPlusReportedUse = r.income.netTax + r.sheet.due ∧
   (∀ l, x.person.localTaxes? = some l → ∀ b a u t,
     let question := filingSteps l r b a u t
     let w := orderFor question
     Gives .incomeReturn (.allocation question) (.allocation w) ∧
        w.distribution = some r.settlement ∧ w.personalEntry = some r.line)
theorem income_including_use (x : Shopper) (v : Combined)
    (ok : incomeAndUse x = .ok v) : Cleared x v := by
   have j := connects_filing _ _ ok
   refine ⟨price_tax_and_duties _ _ j.2.1,j,?_,?_,(reported_net _ _ ok).1,?_,?_⟩
   · rw [entered]; exact liftRule Reply.registration (registration_excluded _ _ ok)
   · intro positive paid
     rw [entered]; exact liftRule Reply.election (legal_choice _ _ ok paid positive)
   · obtain ⟨l,e,_⟩ := j.2.2.2.2
     have ⟨_,_,p,s⟩ := form_and_allocation _ _ ok l e .neither 0 0 0
     rw [p,s]
   · intro l e b a u t
     have ⟨d,m,_⟩ := form_and_allocation _ _ ok l e b a u t
     exact ⟨by rw [entered];rfl,d,m⟩

def animalCodes := [Code.wildlife,.bothParks,.zooRetail]
def AnimalTransfer (q : ZooTransfer) :=
   Gives .wildlife (.wildlife q) (.wildlife q.buyer.memberAZA) ∧
   Gives .bothParks (.wildlife q) (.wildlife false) ∧ Gives .zooRetail (.wildlife q) (.wildlife true)
theorem three_wildlife_questions (q : ZooTransfer) (t : zoological .retailerOwes q) :
   AnimalTransfer q := by
   obtain ⟨a,b⟩ := transfer_and_local_use q t
   have e := Bool.eq_iff_iff.mpr b
   refine ⟨?_,?_,?_⟩
   · rw [entered]; exact liftRule Reply.wildlife (congrArg some e)
   · rw [entered]; exact liftRule Reply.wildlife (congrArg some a)
   · rw [entered]; exact liftRule Reply.wildlife (congrArg some t)
end TaxLaw.GoodsLaw
