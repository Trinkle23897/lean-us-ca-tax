import TaxLaw.RetailReconciliation
namespace TaxLaw.GoodsLaw
open Lean
structure Shopper where
    person : Personal.Input
    onlyItem : Order
    electTable : Bool
    ordinaryPersonalItemOnlyOriginal540NoPermitNoRequiredRegistrationVerified : Bool
    deriving Repr,ToJson,FromJson
def returnFacts (x : Shopper) (v : Posting) : PurchaseTax.Purchases :=
    ⟨x.person,[asPurchase x.onlyItem v.amounts],x.electTable,false,
         x.ordinaryPersonalItemOnlyOriginal540NoPermitNoRequiredRegistrationVerified⟩
structure Combined where
    merchant : Posting
    form : PurchaseTax.Filed
    deriving Repr,ToJson
def ready (x : Shopper) := x.onlyItem.site == .purchasedOutsideUsedHere &&
    x.onlyItem.caDirectUnrelatedToReceipt+x.onlyItem.amountOnConformingReceipt+
      x.onlyItem.otherAmountCollectedAsTax == 0
def incomeAndUse (x : Shopper) : Except String Combined :=
   if !ready x then .error "Use only for one outside purchase without California payments or collections."
   else match post x.onlyItem with
   | .error e => .error e
   | .ok w => (PurchaseTax.file (returnFacts x w)).map (fun v => ⟨w,v⟩)
def rowFor (s : Posting) : PurchaseTax.Row := ⟨s.sellerAndBuyer.tax,false⟩
def Joined (x : Shopper) (v : Combined) :=
   ready x ∧ post x.onlyItem = .ok v.merchant ∧ Personal.calculate x.person = .ok v.form.income ∧
      PurchaseTax.compute91 v.form.income.california.worldAGI x.electTable [rowFor v.merchant] = .ok v.form.sheet ∧
      ∃ l, x.person.localTaxes? = some l ∧ v.form = PurchaseTax.settle v.form.income l v.form.sheet false
theorem connects_filing (x : Shopper) (v : Combined) (ok : incomeAndUse x = .ok v) : Joined x v := by
  unfold incomeAndUse at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i p res
  cases k : PurchaseTax.file (returnFacts x p) <;> simp [k,Except.map] at ok
  cases ok
  have z := (same_invoice _ _ res).2.2.2.1
  unfold PurchaseTax.file at k
  split at k <;> try contradiction
  split at k <;> try contradiction
  rename_i l c xs lval cval rows
  have items : xs = [rowFor p] := by
    simp [returnFacts,List.mapM.loop,List.mapM,PurchaseTax.retailRow,z,Except.map,Bind.bind,Except.bind] at rows
    split at rows <;> try contradiction
    rename_i b e
    change Except.ok [b] = Except.ok xs at rows
    cases rows
    split at e <;> try contradiction
    cases e; rfl
  split at k <;> try contradiction
  split at k <;> try contradiction
  cases k
  subst xs
  refine ⟨by grind,res,cval,?_,l,lval,rfl⟩
  assumption
def yearFacts (v : Posting) : BuyerYear :=
   ⟨2025,false,false,false,false,0,[⟨v.amounts.salesPriceCents,true,false,false,false⟩]⟩
theorem registration_excluded (x : Shopper) (v : Combined) (ok : incomeAndUse x = .ok v) :
    registerBuyer false (yearFacts v.merchant) = some none := by
   obtain ⟨site,p,_,done,_⟩ := connects_filing _ _ ok
   have s : localSale x.onlyItem = false := by grind [ready,localSale]
   have lt := (PurchaseTax.use_worksheet _ _ _ _ done).1
   have r := (both_measures _ _ _ (same_invoice _ _ p).2.2.2.1).2.2.1
   simp [PurchaseTax.cost,rowFor,r,charged,statutoryBase,amount,s] at lt
   simp [registerBuyer,yearFacts,SalesAct.qualified,annually,PurchaseTax.purchaser,PurchaseTax.count,lt]
end TaxLaw.GoodsLaw
