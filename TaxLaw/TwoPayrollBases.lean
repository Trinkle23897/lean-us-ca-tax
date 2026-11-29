import TaxLaw.GuaranteedShare
namespace TaxLaw.BarrierLaw
open Lean
open TaxCode.Individual
-- Values in 1/10,000 of a dollar. Apply the Social Security
-- ceiling separately to each worker under §1402(b) before
-- summing on a joint return. Input identifies the parts exempt
-- under an operative §233 agreement. §3101 extra on wages is
-- a separate liability. Output unit is 1/10,000,000 of a dollar.
structure Payroll where
 filing : Filing
 socialBase : Nat
 medicalBase : Nat
 socialExclusivelyForeign : Nat
 medicalExclusivelyForeign : Nat
 wagesFor8959 : Nat
 individualBasesAndCoverageChecked : Bool
 deriving Repr,FromJson,ToJson
structure ScheduleSE where
 social : Nat
 medical : Nat
 extraOnSelfEmployment : Nat
 deriving Repr,DecidableEq,ToJson
def domesticBase (x : Payroll) :=
 x.individualBasesAndCoverageChecked &&
 x.socialExclusivelyForeign≤x.socialBase && x.medicalExclusivelyForeign≤x.medicalBase &&
 x.socialBase-x.socialExclusivelyForeign≤x.medicalBase-x.medicalExclusivelyForeign &&
 x.socialBase≤x.medicalBase
def under1401 (x : Payroll) : Option ScheduleSE :=
 let m:=x.medicalBase-x.medicalExclusivelyForeign
 let lhs:=((A.amtThreshold x.filing).toNat-x.wagesFor8959)*10000
 if domesticBase x then some ⟨124*(x.socialBase-x.socialExclusivelyForeign),29*m,9*(m-lhs)⟩ else none
def Additional (x : Payroll) (v : ScheduleSE) :=
 let threshold:=if x.filing=.mfj then 250000 else if x.filing=.mfs then 125000 else 200000
 let medical:=x.medicalBase-x.medicalExclusivelyForeign
 let used:=x.wagesFor8959*10000
 domesticBase x ∧
 v.social=124*(x.socialBase-x.socialExclusivelyForeign) ∧ v.medical=29*medical ∧
 v.extraOnSelfEmployment+9*(used-threshold*10000)=9*(used+medical-threshold*10000)
theorem wages_first (x : Payroll) (v : ScheduleSE) :
 under1401 x=some v ↔ Additional x v := by
 have th:(A.amtThreshold x.filing).toNat =
      (if x.filing=.mfj then 250000 else if x.filing=.mfs then 125000 else 200000):=by
    cases x.filing <;>decide
 cases v;simp only [under1401,Additional,←th]
 split <;>simp_all only [ScheduleSE.mk.injEq,Option.some.injEq,true_and,false_and,reduceCtorEq]<;>omega
def twoBases (w p : Nat) : Payroll :=
 ⟨.single,(A.oasdiBase10k p w).toNat,(A.seIncome10k p).toNat,0,0,w,true⟩
theorem covered_abroad (x : Payroll) (v : ScheduleSE) (ok : Additional x v)
    (a : x.socialExclusivelyForeign=x.socialBase) (b : x.medicalExclusivelyForeign=x.medicalBase) :
 v.social=0 ∧ v.medical=0 ∧ v.extraOnSelfEmployment=0:=by
 simp only [Additional,a,b,Nat.sub_self] at ok;omega
end TaxLaw.BarrierLaw
