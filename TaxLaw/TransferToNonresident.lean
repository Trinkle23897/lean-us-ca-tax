import TaxLaw.TwoPayrollBases
import TaxLaw.SelfEarnings
namespace TaxLaw.BarrierLaw
open Lean
open TaxCode.Individual
/-- Ordinary partnership, nondealer. Single U.S. taxpayer, age
    35, nonresident of CA all year, only W-2 earnings and a
    current §707(c) payment. No partner expenses, RRTA, AMT
    differences, income-linked share, credit or other income.
    Status as a limited partner *as such* under §1402(a)(13),
    §199A exclusion of all amounts and apportionment separately
    established. For services, all fixed pay is remuneration. -/
structure AwayPartner where
 wages : Nat
 wagesSourcedHere : Nat
 pay : Guarantee
 /-- Schedule P proportional receipts. Below $1m, confirm all the
     net amount is attributable to qualifying business income. -/
 aggregateTradeReceipts : Nat
 onlyTheseAmountsAndNoQBI : Bool
 limitedPartnerAsSuchAndRemunerationConfirmed : Bool
 fullYearNonresidentAndTaxFacts : Bool
 deriving Repr,FromJson,ToJson
def eligiblePartner (x : AwayPartner) :=
 x.onlyTheseAmountsAndNoQBI && x.fullYearNonresidentAndTaxFacts &&
 x.limitedPartnerAsSuchAndRemunerationConfirmed &&
 x.wagesSourcedHere≤x.wages && 40000≤x.wages &&
 x.wages+x.pay.fixedRegardlessOfIncome≤200000 && x.pay.partnershipIncomePercentageAmount==0
def selfPaid (x : AwayPartner) :=
 if SE.count (.limitedPartner x.pay.services) then x.pay.fixedRegardlessOfIncome else 0
def halfPaid (x : AwayPartner) := (A.halfSeTaxCore (selfPaid x) x.wages).toNat
def shareOfDeduction (x : AwayPartner) (k : Classified) :=
 if selfPaid x==0 then 0 else apportion ⟨k.californiaSourceForNonresident,k.includedByPartner⟩ (halfPaid x)
def partnerReturn (x : AwayPartner) (k : Classified) : Personal.Input :=
 let earned:=selfPaid x
 let h:Household:={California.Examples.worker with
   wages:=x.wages,seIncome:=earned,otherIncome:=(k.includedByPartner:Int)-earned}
 let share:=(k.californiaSourceForNonresident:Int)-shareOfDeduction x k
 let business:California.BusinessAMT:=⟨x.aggregateTradeReceipts,(k.includedByPartner:Int)-halfPaid x,0⟩
 let amount:=California.businessAMT {business with taxableBusinessIncome:=share}
 let a:California.Source:=⟨(x.wagesSourcedHere:Int)+share,amount⟩
 let c:={California.Examples.resident 0 with
     residence:=.nonresident a,preferences:={business:=some business}}
 {base:={California.Examples.owner with
    household:=h,california:=c,federalItemize:=some false,californiaItemize:=some false},
  businessDeduction? := some QBI.empty}
structure PartnerResult where
 fixed : Classified
 exactSE : ScheduleSE
 allocatedDeduction : Nat
 owner : Personal.Output
 deriving Repr,ToJson
def postedPartner (x : AwayPartner) (k : Classified) (s : ScheduleSE) (t : Personal.Output) :=
 t.federal.line.agi==(x.wages:Int)+k.includedByPartner-halfPaid x &&
 t.california.worldAGI==t.federal.line.agi &&
 t.california.source.agi==(x.wagesSourcedHere:Int)+k.californiaSourceForNonresident-shareOfDeduction x k &&
 t.federal.line.seTax==roundDollar (s.social+s.medical:Nat) 10000000 &&
 t.federal.line.additionalMedicare==0 && s.extraOnSelfEmployment==0 && t.federal.line.qbiDeduction==0 &&
 t.netTax==t.federal.line.netTax+t.california.netTax
def partnerTax (x : AwayPartner) : Except String PartnerResult :=
 match eligiblePartner x,forServicesOrCapital x.pay,under1401 (twoBases x.wages (selfPaid x)) with
 | true,some k,some s=>(Personal.calculate (partnerReturn x k)).bind fun t=>
   if postedPartner x k s t then .ok ⟨k,s,shareOfDeduction x k,t⟩
   else .error "Reconcile the guaranteed payment, Schedule SE, QBI and both columns of 540NR."
 | _,_,_=>.error "Check limited-partner status, income character, capitalization, QBI and California apportionment."
def BothPartnerTaxes (x : AwayPartner) (v : PartnerResult) :=
 eligiblePartner x ∧ PaidByFirm x.pay v.fixed ∧
 Additional (twoBases x.wages (selfPaid x)) v.exactSE ∧
 v.allocatedDeduction=shareOfDeduction x v.fixed ∧
 Personal.calculate (partnerReturn x v.fixed)=.ok v.owner ∧ postedPartner x v.fixed v.exactSE v.owner
theorem net_from_partnership (x : AwayPartner) (v : PartnerResult) :
 partnerTax x=.ok v ↔ BothPartnerTaxes x v := by
 constructor
 · intro h
   unfold partnerTax at h
   split at h <;>try contradiction
   rename_i k s p q a
   cases g:Personal.calculate (partnerReturn x k) <;>simp only [g,Except.bind] at h <;>try contradiction
   split at h <;>try contradiction
   cases Except.ok.inj h
   exact ⟨p,(before_capitalization ..).mp q,(wages_first ..).mp a,rfl,g,by assumption⟩
 · cases v;dsimp only [BothPartnerTaxes]
   rintro ⟨m,y,n,rfl,t,g⟩
   simp only [partnerTax,m,(before_capitalization ..).mpr y,(wages_first ..).mpr n,t,Except.bind,g,ite_true]
def paymentSample (service : Bool) (pct : Nat) : AwayPartner :=
 ⟨80000,16000,guaranteedAmount service pct,1200000,true,true,true⟩
end TaxLaw.BarrierLaw
