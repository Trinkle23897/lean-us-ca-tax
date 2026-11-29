import TaxLaw.LossByMember
namespace TaxLaw.CarryLaw
open Lean
open Loss
-- CARES Act §2304(b)(2)(B) is the exception in RTC §17560.5(c).
-- California follows the employee-services exclusion, NOT the new
-- capital loss exclusion in §2304(b)(3). FTB 3461 line 11 has a
-- specific worksheet for a Schedule D loss limited to $3,000.
structure BusinessBook where
 joint : Bool
 ordinaryAfterEarlierLimits : Int
 totalNetCapital : Int
 netCapitalFromBusiness : Int
 employeeNetExcluded : Int
 priorCaliforniaExcess : Nat
 ownerYearBasisRiskAndPassiveResolved : Bool
 deriving Repr,ToJson,FromJson
def capitalUS (x : BusinessBook) :=
 admittedGains ⟨0,0,x.netCapitalFromBusiness,x.totalNetCapital⟩
def capitalFTB (x : BusinessBook) : Option Int :=
 if x.totalNetCapital≤ -3000 && x.netCapitalFromBusiness≤0
 then some (max (-3000) x.netCapitalFromBusiness)
 else if x.totalNetCapital=0 ∧ x.netCapitalFromBusiness=0 then some 0 else none
def classifiedBusiness (ca : Bool) (x : BusinessBook) :=
 if !x.ownerYearBasisRiskAndPassiveResolved then none
 else if ca then capitalFTB x else some (capitalUS x:Int)
def CapitalInTrade (ca : Bool) (x : BusinessBook) (k : Int) :=
 x.ownerYearBasisRiskAndPassiveResolved ∧
 if ca then (x.totalNetCapital≤ -3000 ∧ x.netCapitalFromBusiness≤0 ∧
    k=max (-3000) x.netCapitalFromBusiness) ∨
   (x.totalNetCapital=0 ∧ x.netCapitalFromBusiness=0 ∧ k=0)
 else k=max 0 (min x.netCapitalFromBusiness x.totalNetCapital)
theorem employee_items_outside (ca : Bool) (x : BusinessBook) (k : Int) :
 classifiedBusiness ca x=some k ↔ CapitalInTrade ca x k := by
 unfold classifiedBusiness CapitalInTrade capitalFTB capitalUS admittedGains
 cases ca <;> simp <;>grind
def checkExcess (ca : Bool) (x : BusinessBook) :=
 (classifiedBusiness ca x).map fun amount=>
  resolve ca x.joint (x.ordinaryAfterEarlierLimits+amount) x.priorCaliforniaExcess
def Adjusted (ca : Bool) (x : BusinessBook) (k : Int) (v : BusinessUse) :=
 let business:=x.ordinaryAfterEarlierLimits+k
 let limit:Int:=if x.joint then 626000 else 313000
 v.currentNotAllowed=(-business-limit).toNat ∧
 v.previousReleased=(if ca then min x.priorCaliforniaExcess
      (if business<0 then (business+limit).toNat else business.toNat) else 0) ∧
 v.adjustedIncome=business+v.currentNotAllowed-v.previousReleased ∧
 (ca → v.leavesAsNOL=0 ∧ v.leavesAsExcess+v.previousReleased=x.priorCaliforniaExcess+v.currentNotAllowed) ∧
 (¬ca → v.leavesAsExcess=0 ∧ v.leavesAsNOL=v.currentNotAllowed)
theorem amount_to_carry (ca : Bool) (x : BusinessBook) (v : BusinessUse) :
 checkExcess ca x=some v ↔ ∃ k,CapitalInTrade ca x k ∧ Adjusted ca x k v := by
 have per (k : Int) : resolve ca x.joint (x.ordinaryAfterEarlierLimits+k) x.priorCaliforniaExcess=v ↔
     Adjusted ca x k v := by
   cases v;unfold Adjusted resolve priorRoom excess threshold
   cases ca <;>cases x.joint <;>simp <;>grind
 simp only [checkExcess,Option.map_eq_some_iff,employee_items_outside,per]
theorem no_wage_shield (ca : Bool) (x : BusinessBook) (w : Int) :
 checkExcess ca {x with employeeNetExcluded:=w} = checkExcess ca x:=rfl
def lossAtWork (k : Int) : BusinessBook :=
 ⟨false,-312000,-7000,k,425000,0,true⟩
theorem same_securities (x : BusinessBook) (verified : x.ownerYearBasisRiskAndPassiveResolved)
  (cap : x.totalNetCapital≤ -3000) (activity : x.netCapitalFromBusiness≤0) :
 classifiedBusiness false x=some 0 ∧
 classifiedBusiness true x=some (max (-3000) x.netCapitalFromBusiness) := by
 simp [employee_items_outside,CapitalInTrade,verified,cap,activity];omega
end TaxLaw.CarryLaw
