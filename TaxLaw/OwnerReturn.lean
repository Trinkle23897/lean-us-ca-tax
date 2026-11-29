import TaxLaw.OwnerLiabilities
namespace TaxLaw.OwnerBill
open Lean
open Quoted
def withReceipt (q : Facts) (v : Retail.Duty) :=
  {q.sales with charges := OptionalSales.consumer q.paid v :: q.sales.charges}

theorem traced (q : Facts) (r : Result) (ok : file q = .ok r) :
    let sale := r.final.collection
    let taxes := r.final.income.taxes
    let elected := OptionalSales.elect (withReceipt q sale) r.final.income.worksheet.tableDollars
    let cash := q.personalStateWithholding + q.employeeSDI
    r.entity.federalOrdinaryAndQBI + outlay q.company = r.entity.stateOrdinary ∧
    CountyCharge.extend q.plan = .ok r.securedBill ∧
    r.eligiblePropertyDollars = Parcel.paidDollars q.remitted ∧
    Retail.calculate q.paid.seller = .ok sale ∧ q.paid.amountActuallyPaidCents = sale.tax.netCents ∧
    q.paid.id ∉ q.sales.charges.map OptionalSales.Charge.id ∧
    taxes.netTax = taxes.federal.line.netTax + taxes.california.netTax ∧
    ∃ a, taxes.events.localTaxes? = some a ∧ a.incomePaid = cash ∧
      a.stateBeforeLimit = r.eligiblePropertyDollars ∧
      a.federalBeforeCap = r.eligiblePropertyDollars + SALT.chosen cash elected := by
  obtain ⟨_,_,_,x,h,bill,hc,ad,eq,paidProps⟩ := separate_liabilities q r ok
  obtain ⟨_,_,e,f,_⟩ := shareholder _ _ _ _ bill
  obtain ⟨extended,_,_,_⟩ := CountyCharge.complete_receipt _ _ hc
  have fees : r.eligiblePropertyDollars = Parcel.paidDollars q.remitted := by
    rw [paidProps]
    unfold CountyCharge.file at hc
    cases de : CountyCharge.extend (roll q x).plan with
    | error _ => simp [de,Bind.bind,Except.bind] at hc
    | ok t =>
      cases px : Parcel.paidAgainst (CountyCharge.receipts (roll q x)) t <;>
        simp [de,px,Bind.bind,Except.bind] at hc
      cases hc
      exact (CountyCharge.entered_and_paid _ _ _ px).2.1
  obtain ⟨seller,joint,receipt,unique,_⟩ := OptionalSales.sales_to_income _ _ ad
  obtain ⟨prepared,l,le,_,_,_,_,agree,_,_⟩ := OptionalSales.results _ _ joint
  simp only [OptionalSales.agree,Bool.and_eq_true,beq_iff_eq] at agree
  change some (Parcel.addProperty q.remitted (personal q)) = some l at le
  cases Option.some.inj le
  obtain ⟨s,_,fed,ca⟩ := three_accounts q (OptionalSales.elect (withReceipt q r.final.collection)
                                          r.final.income.worksheet.tableDollars)
  exact ⟨e.trans f.symm,by rw [eq]; exact extended,fees,seller,
         (OptionalSales.payment_only _ _ receipt).1,unique,agree.2,
         _,agree.1.1.2,s,ca.trans fees.symm,by rw [fees]; exact fed⟩
end TaxLaw.OwnerBill
