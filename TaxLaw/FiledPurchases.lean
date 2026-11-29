import TaxLaw.OnePurchaseReturn
namespace TaxLaw.GoodsLaw
open Lean
open PurchaseTax (Filed)
def plan (x : Shopper) (v : Combined) (compliant : Bool) : Election :=
    ⟨⟨.personal18501,true,2025,2025,2025,decide (0 < v.form.reported),false,.tangible⟩,
       v.merchant.sellerAndBuyer.tax.baseCents,false,v.form.reported,false,false,decide (0 < v.form.reported),compliant,x.electTable⟩
def status (x : Shopper) (v : Combined) (compliant : Bool) : Consequences :=
    let small := decide (v.merchant.amounts.salesPriceCents < 100000)
    ⟨true,small,some ⟨true,true,compliant,true,7,x.electTable && small⟩,some (2*v.form.reported,0)⟩
theorem legal_choice (x : Shopper) (v : Combined) (ok : incomeAndUse x = .ok v) (paid : Bool) (positive : 0 < v.form.reported) :
    electionResult (plan x v paid) = some (status x v paid) := by
   obtain ⟨j,p,_⟩ := connects_filing _ _ ok
   have s : localSale x.onlyItem = false := by grind [ready,localSale]
   have r := (both_measures _ _ _ (same_invoice _ _ p).2.2.2.1).2.2.1
   rw [one_thousand_each]
   simp [positive,Elected,TablePermitted,Permit,plan,validChoice,Identifies,status,r,charged,amount,statutoryBase,s]

def appliedMoney (l : SALT.Ledger) (f : Filed) :=
      l.caWithholding + ((SALT.estimates l).map (·.amount)).sum +
            (f.income.california.totalTax-f.income.california.netTax).toNat
-- The dates and approval status are external facts, unused when
-- deriving the two financial fields; this theorem quantifies over them.
def filingSteps (l : SALT.Ledger) (s : Filed) (response : PurchaseTax.Response)
    (elapsed received processed : Nat) : Compliance :=
    ⟨.personal18501,2025,response,elapsed,true,
      ⟨appliedMoney l s,s.reported,s.income.california.totalTax.toNat,false,received,processed⟩⟩
theorem form_and_allocation (x : Shopper) (v : Combined) (ok : incomeAndUse x = .ok v)
    (l : SALT.Ledger) (hl : x.person.localTaxes? = some l)
    (response : PurchaseTax.Response) (elapsed received processed : Nat) :
    let r := orderFor (filingSteps l v.form response elapsed received processed)
    r.distribution = some v.form.settlement ∧ r.personalEntry = some v.form.line ∧
       v.form.netTaxPlusReportedUse = v.form.income.netTax + v.form.reported ∧
       v.form.reported = v.form.sheet.due := by
   obtain ⟨_,_,_,_,l',e,t⟩ := connects_filing _ _ ok
   rw [hl] at e; cases e
   rw [t]
   simp [orderFor,filingSteps,PurchaseTax.instructions,PurchaseTax.settle,appliedMoney]
theorem reported_net (x : Shopper) (v : Combined) (h : incomeAndUse x = .ok v) :
  v.form.sheet.actualNetCents = v.merchant.sellerAndBuyer.buyerUseOutstanding ∧
   v.form.sheet.fromTable ≤ v.form.sheet.due ∧
   v.form.sheet.due+v.form.sheet.otherStateCredit = v.form.sheet.beforeCredit := by
   obtain ⟨a,b,_,s,_⟩ := connects_filing _ _ h
   have j : x.onlyItem.site = .purchasedOutsideUsedHere := by grind [ready]
   have balance := (balance_when_used _ _ b j).1
   have n : v.merchant.sellerAndBuyer.tax.netCents = v.merchant.sellerAndBuyer.buyerUseOutstanding := by
     simp [debts,caPayments,separateRelease,VehicleFlow.obligations,VehicleFlow.brokerRelease,
           provenPaid,VehicleFlow.brokerDebt] at balance
     grind [ready]
   have w : v.form.sheet = PurchaseTax.worksheet v.form.income.california.worldAGI
                       x.electTable [rowFor v.merchant] := by unfold PurchaseTax.compute91 at s; grind
   rw [w]
   have m := PurchaseTax.capped_here v.form.income.california.worldAGI x.electTable [rowFor v.merchant]
   exact ⟨by simp [PurchaseTax.worksheet,PurchaseTax.unpaid,rowFor,n],m.2.1,m.2.2.1⟩
end TaxLaw.GoodsLaw
