import TaxLaw.CloselyHeldRental
namespace TaxLaw.BarrierLaw
open Lean
/-- Mature ordinary US C corporation wholly operating in CA.
    No PHC, accumulated earnings, special industry, BEAT/CAMT,
    combined reporting, Schedule P or other adjustments. Known
    §164 amount allocable entirely to the other active business,
    after timing. No suspended vintage or passive gains. -/
structure MixedCompany where
 beforeStateTaxes : Office
 service : Client
 currentDeductibleTaxes : Nat
 allCAOrdinaryWithoutMinimumDifferences : Bool
 deriving Repr,ToJson,FromJson
def classifications (x : MixedCompany) :=
 let p:=x.beforeStateTaxes
 x.allCAOrdinaryWithoutMinimumDifferences && !p.personalHolding &&
 p.currentRentalLoss+x.currentDeductibleTaxes≤p.activeNetIncome &&
 p.totalReceipts≤25000000 && p.activeNetIncome≤p.totalReceipts &&
 [false,true].all (fun ca=>(serviceType ca x.service).any fun k=>
    !k.mayAllocate && k.personalService465==p.service465 && k.personalService469==p.service469)
def federalOffice (x : MixedCompany) :=
 {x.beforeStateTaxes with activeNetIncome:=x.beforeStateTaxes.activeNetIncome-x.currentDeductibleTaxes}
def smallFirm (x : MixedCompany) (u c : CUses) :=
 let n:=x.beforeStateTaxes.totalReceipts
 let profile:={Cases.regularCA with sales:=⟨n,n⟩}
 {Cases.company with
  operatingProfit:=(x.beforeStateTaxes.activeNetIncome:Int)-u.deduct,
  stateAdjustmentBeforeSourcing:=(u.deduct:Int)-c.deduct,
  stateDeduction:=.paidOrAccrued x.currentDeductibleTaxes,
  state:={Cases.company.state with activities:=profile}}
structure CompanyRentalYear where
 federal : CUses
 state : CUses
 tax : Corp.Both
 deriving Repr,ToJson
def paidSeparately (x : MixedCompany) (u c : CUses) (t : Corp.Both) :=
 t.federal.beforeLoss+u.deduct+x.currentDeductibleTaxes==(x.beforeStateTaxes.activeNetIncome:Int) &&
 t.caBeforeLoss+c.deduct==(x.beforeStateTaxes.activeNetIncome:Int) &&
 t.netTax==t.federal.netTax+t.california.tax
def bothOffices (x : MixedCompany) : Except String CompanyRentalYear :=
 match classifications x,useAtOffice false (federalOffice x),useAtOffice true x.beforeStateTaxes with
 | true,some u,some c=>(Corp.calculate (smallFirm x u c)).bind fun t=>
   if paidSeparately x u c t then .ok ⟨u,c,t⟩
   else .error "Reconcile both renter liabilities and the allowable state tax deduction."
 | _,_,_=>.error "Confirm the two service classifications, ownership, employees, net active income, tax expense, and entity scope."
def CompanyClaim (x : MixedCompany) (v : CompanyRentalYear) :=
 classifications x ∧ CompanyLimits false (federalOffice x) v.federal ∧
 CompanyLimits true x.beforeStateTaxes v.state ∧
 Corp.calculate (smallFirm x v.federal v.state)=.ok v.tax ∧ paidSeparately x v.federal v.state v.tax
theorem same_firm (x : MixedCompany) (v : CompanyRentalYear) :
 bothOffices x=.ok v ↔ CompanyClaim x v := by
 constructor
 · intro h; unfold bothOffices at h
   split at h <;>try contradiction
   rename_i u c z p q
   cases k:Corp.calculate (smallFirm x u c) <;>simp only [k,Except.bind] at h <;>try contradiction
   split at h <;>try contradiction
   cases Except.ok.inj h
   exact ⟨z,(corporation_tiers ..).mp p,(corporation_tiers ..).mp q,k,by assumption⟩
 · cases v;dsimp only [CompanyClaim]
   rintro ⟨z,p,q,t,g⟩
   simp only [bothOffices,z,(corporation_tiers ..).mpr p,(corporation_tiers ..).mpr q,t,Except.bind,g,ite_true]
def companyReceipts (n : Nat) (service : Bool) : MixedCompany :=
 let k:={practitioner 5200 with principallyServices:=service,oneClientIncluding144a3Related:=false}
 ⟨{propertyManagement n with service465:=service,service469:=service},k,18000,true⟩
end TaxLaw.BarrierLaw
