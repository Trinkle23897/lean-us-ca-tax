import TaxLaw.IssuerFiling
namespace TaxLaw.EnterpriseLaw
open Lean
open California (portion)
open California.Enterprise (Corporation CorporateLine cRate minimum)
def regularBps (finance : Bool) := if finance then 1084 else 884
theorem measured_whole (finance : Bool) (net : Int) (k : 0 ≤ net) :
    portion net (cRate finance) = (onIncome net.toNat (regularBps finance) : Int) := by
   cases finance <;> simp [portion,California.nearest,cRate,onIncome,regularBps] <;> omega
theorem actual_measure (p : Corporation) (trade : Bool) :
    let a := Corp.assessed p trade
    a.minimum = minimum p.status ∧ 0 ≤ a.minimum ∧ 0 ≤ a.taxable ∧
     a.regular = max a.minimum (onIncome a.taxable.toNat (regularBps p.financial) : Int) ∧
     (trade → a.tax = a.minimum) ∧ a.tax = a.regular - a.credits + a.amt := by
   have mn : 0 ≤ minimum p.status := by cases p.status <;> simp [minimum]
   have ti : 0 ≤ (California.Enterprise.corporate p).taxable :=
      Int.le_max_left 0 _
   have u := measured_whole p.financial _ ti
   unfold Corp.assessed
   split
   · simp [onIncome,mn];omega
   · change _ ∧ _ ∧ _ ∧ max (minimum p.status) _ = _ ∧ _
     exact ⟨rfl,mn,ti,congrArg (max (minimum p.status)) u,by grind,rfl⟩
def minimumQuestion (f : Firm) (r : CompanyResult) : SubjectFirm :=
   ⟨f.company.state.activities,r.attributed.doingUnder23101,Franchise.ordinary⟩
def regularQuestion (f : Firm) (r : CompanyResult) : MeasureCase :=
    let c := r.tax.california
    ⟨f.kind,r.attributed.doingUnder23101,r.tax.protectedTrade,false,calendar25,
      ⟨2025,false,false,false⟩,true,⟨0,c.taxable.toNat,0,c.minimum.toNat⟩⟩
def sourceQuestion (r : CompanyResult) : SourceProfit :=
   ⟨calendar25,false,false,false,r.tax.california.taxable.toNat,r.tax.california.minimum.toNat⟩
def CorrectAmounts (f : Firm) (r : CompanyResult) :=
   let u := f.company
   let c := r.tax.california
   let v := r.tax.federal
   r.tax.doingBusiness = r.attributed.doingUnder23101 ∧
   c.minimum = minimumFor (minimumQuestion f r) ∧ 0 ≤ c.minimum ∧ 0 ≤ c.taxable ∧
   c.regular = max c.minimum (onIncome c.taxable.toNat (regularBps u.state.bankOrFinancial) : Int) ∧
   (r.tax.protectedTrade → c.tax = c.minimum) ∧ c.tax = c.regular - c.credits + c.amt ∧
   Imposition.corporate ⟨u.us.liability,v.loss.taxable⟩ = .imposed (21*v.loss.taxable) v.regular ∧
   r.tax.caTaxDeductibleFederally = Corp.deduct u.stateDeduction c.tax ∧
   v.beforeLoss + r.tax.caTaxDeductibleFederally =
      u.operatingProfit + u.federalAdjustment + u.nonbusinessHere + u.nonbusinessElsewhere ∧
   r.tax.netTax = c.tax + v.netTax
theorem tax_from_both_books (f : Firm) (r : CompanyResult) (ok : JointFirm f r) :
    CorrectAmounts f r := by
   obtain ⟨_,matchForm,_,b,_,eqn⟩ := ok
   obtain ⟨u,_⟩ := registration_and_industry _ _ matchForm
   simp only [CorrectAmounts,eqn]
   let a := f.company.state.activities
   let d := r.attributed.doingUnder23101
   let n := b.caBeforeLoss-f.company.nonbusinessHere
   have k := actual_measure (Corp.parameters f.company.state (Corp.status a d) (n+f.company.nonbusinessHere))
         (f.company.state.solicitation.any (Corp.protectedSale a.incorporatedHere))
   refine ⟨rfl,?_,k.2.1,k.2.2.1,k.2.2.2.1,k.2.2.2.2.1,k.2.2.2.2.2,?_,rfl,
          Corp.paid_once _ _ _,rfl⟩
   · exact k.1.trans (Franchise.agrees_with_ordinary a d).symm
   · exact Imposition.ordinary_company _ _ u
end TaxLaw.EnterpriseLaw
