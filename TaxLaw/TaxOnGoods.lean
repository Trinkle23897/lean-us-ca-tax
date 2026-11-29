import TaxLaw.GoodsRules
namespace TaxLaw.GoodsLaw
open Lean
def Gives (c : Code) (q : Question) (v : Reply) :=
   consequence ⟨c,some true,q⟩ = .effect v
theorem entered (c : Code) (q : Question) (v : Reply) :
    Gives c q v ↔ (findRule c q).result = some v := by
  change LiteralLaw.attach (program c) (some true) q = .effect v ↔ _
  rw [LiteralLaw.complete_effect]
  simp [program,library,ByText.Group.program,(findRule c q).correct v]
theorem liftRule {α : Type} (ctor : α → Reply) {v : α} {r : Option α}
   (ok : r = some v) : r.map ctor = some (ctor v) := by rw [ok];rfl
def accountCodes := [Code.salesPrice,.grossReceipts,.baseSale,.baseUse,.collecting,.retailerDebt,.unpaid,.priorCredit,.saleTaxed]
def RelevantBase (sale : Bool) := if sale then Code.grossReceipts else .salesPrice
def RelevantImposition (sale : Bool) := if sale then Code.baseSale else .baseUse
def ChargedUnder (x : Order) (v : Posting) :=
    let b := v.amounts
    let d := v.sellerAndBuyer
    Gives (RelevantBase (localSale x)) (.countBasis x.invoice) (.countBasis b) ∧
    Gives (RelevantImposition (localSale x)) (.schedule (statutoryBase x b))
             (.schedule (some (d.tax.baseCents,47500))) ∧
    Calculation x b d.tax ∧
    Gives .collecting (.collection (locationFacts x)) (.collection v.whenUnder6203) ∧
    Gives .retailerDebt (.sellerDue (toState x d.requiredUseCollection)) (.sellerDue v.retailerUseAndExcessDebt) ∧
    (if x.site = .soldAndTakenHere then
        d.retailerSalesLiability = d.tax.netCents ∧ d.buyerUseOutstanding = 0 ∧
        d.requiredUseCollection = 0 ∧ Gives .saleTaxed (.paidLocally ⟨true,false⟩) (.paidLocally true)
     else
        Gives .unpaid (.settle (caPayments x d.tax.netCents)) (.settle (d.buyerUseOutstanding,0)) ∧
        d.retailerSalesLiability = 0 ∧ ∀ l : Levy, VehicleFlow.total (levies l) = d.tax.grossCents →
        ∃ a, Gives .priorCredit (.credits (creditsFor x l)) (.credits a) ∧ a.allowed = d.tax.creditCents)

theorem price_tax_and_duties (x : Order) (v : Posting) (ok : post x = .ok v) : ChargedUnder x v := by
  obtain ⟨conf,b,col,done,debt⟩ := same_invoice _ _ ok
  have ⟨y,d⟩ : x.day.year = 2025 ∧ x.day.valid := by grind [confirmed,California.Date.valid2025]
  have t : x.day.stamp ≠ 19910101 := by unfold California.Date.stamp;omega
  have r := (ordinary_2025 (localSale x) x.day y).1
  have z := (both_measures _ _ _ done).2
  refine ⟨?_,?_,z,?_,?_,?_⟩
  · cases e : localSale x <;> rw [e] at b <;>
       rw [entered] <;> exact liftRule Reply.countBasis b
  · rw [z.2.1]
    have m : afterOverride (localSale x) (statutoryBase x v.amounts) =
           some (some (charged x v.amounts,47500)) := by
       simp [afterOverride,inClass,statutoryBase,charged,d,t,r]
    cases e : localSale x <;> rw [e] at m <;> rw [entered] <;> exact liftRule Reply.schedule m
  · rw [entered];exact liftRule Reply.collection col
  · rw [entered];exact liftRule Reply.sellerDue debt
  · cases s : x.site with
    | soldAndTakenHere =>
       obtain ⟨a,b,c⟩ := at_counter _ _ ok s
       exact ⟨a,c,b,by rw [entered];rfl⟩
    | purchasedOutsideUsedHere =>
       obtain ⟨a,b⟩ := balance_when_used _ _ ok s
       simp only [reduceCtorEq,↓reduceIte]
       refine ⟨by rw [entered];exact liftRule Reply.settle a,b,?_⟩
       intro l h
       obtain ⟨p,w,c⟩ := credit_equals_assessment _ _ l ok h
       exact ⟨p, by rw [entered];exact liftRule Reply.credits w,c⟩
end TaxLaw.GoodsLaw
