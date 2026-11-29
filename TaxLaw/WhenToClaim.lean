import TaxLaw.AfterOneFire
namespace TaxLaw.DamageLaw
open Lean
open California
def HouseAndTax (x : DisasterHouse) (v : RecoveryReturn) :=
 let t:=fireEvent x v.earlierFederal v.earlierState
 appraisedHouse x v.county ∧
 readFiling x.county.filing=some v.county.reassessment ∧
 v.county.payment=postponePay (Parcel.parcelFor x.county,Parcel.requestFor x.county) ∧
 transferLoss (previousUS x)=some v.earlierFederal ∧
 v.earlierState=electedLocally false (previousState x) ∧
 v.realPaidForIncomeTaxes=Parcel.paidDollars x.receiptsOnFiscalBill ∧
 Personal.calculate (wholeHome x t)=.ok v.owner ∧
 v.casualty=claimOnHome t v.owner ∧
 v.owner.events.casualties?=some v.casualty ∧
 v.owner.events.localTaxes?=some (SALT.split (Parcel.addProperty x.receiptsOnFiscalBill x.unrelatedPaid))
theorem assigned_each_year (x : DisasterHouse) (v : RecoveryReturn) (h : damagedResidence x=.ok v) :
 HouseAndTax x v := by
 unfold damagedResidence at h
 obtain ⟨b,_,h⟩:=ExclusionLaw.successfulStep h
 obtain ⟨k,h⟩:=ProtectedLaw.acceptOnly h
 cases e:transferLoss (previousUS x) <;>simp only [e] at h <;>try contradiction
 obtain ⟨o,p,h⟩:=ExclusionLaw.successfulStep h
 obtain ⟨tr,h⟩:=ProtectedLaw.acceptOnly h
 cases Except.ok.inj h
 simp only [HouseAndTax]
 simp at k tr
 grind
def paidOnce (x : DisasterHouse) :=
 let rs:=x.receiptsOnFiscalBill
 (∀ r∈rs,RealLaw.Gives .paid (.taxes (RealLaw.generalTax r)) (.taxes (RealLaw.allowedBasic r)) ∧
         RealLaw.Gives .deductible (.taxes (RealLaw.generalTax r)) (.taxes (RealLaw.allowedBasic r))) ∧
 RealLaw.Gives .omitted (.stateColumn (Parcel.addProperty rs x.unrelatedPaid))
    (.stateColumn (RealLaw.stateColumn x.unrelatedPaid+Parcel.paidDollars rs))
theorem actual_receipts (x : DisasterHouse) (b : Parcel.ChangedBill) (h : appraisedHouse x b) :
 paidOnce x := by
 constructor
 · intro r t
   have j:r.paidToCollector.valid := by
      simp only [appraisedHouse,Bool.and_eq_true,List.all_eq_true] at h
      exact (h.1.2 r t).1.1
   have u:=(RealLaw.outlays r j).1
   constructor <;>rw [RealLaw.entered] <;>exact RealLaw.liftRule _ u
 · rw [RealLaw.entered]
   exact RealLaw.liftRule _ (congrArg some (Parcel.two_bases _ _).2)
-- Synthetic incident and assessments, not an actual fire or
-- emergency postponement. Separate 2025 ledger for other bills.
def hearth (major : Bool) (usDay caDay : Option Nat) : DisasterHouse :=
 let s:=Parcel.damageAt true false 10
 let inc:=Markets.pay 130000
 let d:=s.filing.claim.damage.day
 let pre:Parcel.Remitted:=⟨⟨2024,12,10⟩,300000,30000,0,0⟩
 let post:Parcel.Remitted:=⟨⟨2025,6,5⟩,260000,26000,0,0⟩
 let q:SALT.Ledger:=⟨true,8600,[],1560,0,none,.income,2800,0,none,0⟩
 ⟨s,inc,q,[pre,post],730000,680000,90000,
 if major then .stafford401MajorInArea d else .notFederal,major,true,
 ⟨2026,4,15⟩,usDay.map (Date.mk 2026 10),⟨2026,10,15⟩,caDay.map (Date.mk 2026 10),true⟩
end TaxLaw.DamageLaw
