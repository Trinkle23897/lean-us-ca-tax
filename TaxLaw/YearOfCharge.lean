import TaxLaw.IssuerMeasures
namespace TaxLaw.EnterpriseLaw
open Lean
def orderForFirm (f : Firm) (r : CompanyResult) :=
  AmountDue.mk ⟨regularBps f.company.state.bankOrFinancial,true⟩ .thisYear r.tax.california.regular.toNat
theorem from_net_charge (f : Firm) (r : CompanyResult) (ok : JointFirm f r)
    (a : r.attributed.doingUnder23101) (q : ¬r.tax.protectedTrade) (sub : Bool) :
     annualDecision (classify f.kind) sub (regularQuestion f r) = some (some (orderForFirm f r)) := by
   obtain ⟨_,_,_,e,_⟩ := registration_and_industry _ _ ok.2.1
   obtain ⟨_,_,mn,_,reg,_⟩ := tax_from_both_books _ _ ok
   have t : (classify f.kind != .operating) = f.company.state.bankOrFinancial := by grind
   have eqn : r.tax.california.regular.toNat =
      max r.tax.california.minimum.toNat (onIncome r.tax.california.taxable.toNat
        (regularBps f.company.state.bankOrFinancial)) := by omega
   have canon (k : Bool) : rateFor k calendar25 = some ⟨regularBps k,true⟩ := by
      cases k
      exact measuring_2025.2
      exact measuring_2025.1
   have dates : annualFacts (regularQuestion f r) := by
      change annualFacts ⟨_,_,_,_,calendar25,⟨2025,false,false,false⟩,true,_⟩
      have period : annualPeriod calendar25 := by decide +kernel
      simp [annualFacts,period];rfl
   simp only [annualDecision,dates,Bool.not_true,Bool.false_eq_true,↓reduceIte]
   simp [regularQuestion,orderForFirm,t,canon,taxableHere,a,q,basis,annualBill,eqn]
def sourceForFirm (r : CompanyResult) : NetSource :=
  let c := r.tax.california
  ⟨⟨884,true⟩, onIncome c.taxable.toNat 884,c.regular.toNat-c.minimum.toNat,c.regular.toNat⟩
theorem from_income_only (f : Firm) (r : CompanyResult) (ok : JointFirm f r)
     (no : ¬r.attributed.doingUnder23101) :
     stateIncome (sourceQuestion r) = some (some (sourceForFirm r)) ∧
     (sourceForFirm r).chapter3AfterOffset+(sourceQuestion r).ch2TaxOnSamePeriod = r.tax.california.regular.toNat := by
   obtain ⟨_,_,_,_,e⟩ := registration_and_industry _ _ ok.2.1
   have ordinary : ¬f.company.state.bankOrFinancial := fun y => no (e y)
   obtain ⟨_,_,mn,_,reg,_⟩ := tax_from_both_books _ _ ok
   rw [regularBps,ite_eq_right ordinary] at reg
   have slot : sourcePeriod (sourceQuestion r) := by simp [sourcePeriod,sourceQuestion,calendar25]
   simp only [stateIncome,slot,↓reduceIte]
   simp [sourceQuestion,sourceForFirm,measuring_2025.2,offsetChapter2];omega
end TaxLaw.EnterpriseLaw
