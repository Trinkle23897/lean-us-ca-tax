import TaxLaw.CEmployeeOwners
namespace TaxLaw.BarrierLaw
open Lean
open Passive
deriving instance Repr,FromJson,ToJson for Staff
structure OwnsFirm where
 generalPartner : Bool
 profitPartBP : Nat
 lossPartBP : Nat
 cashPlusOtherFMV : Nat
 netWorth : Nat
 managerEntireTwelve : Bool
 deriving Repr,FromJson,ToJson
def ownerManagement (f : OwnsFirm) :=
 f.managerEntireTwelve && corporatePartner f.generalPartner f.profitPartBP f.lossPartBP
                                      f.cashPlusOtherFMV f.netWorth
def attributedBusiness (f : OwnsFirm) :=
 if f.profitPartBP>10000 || f.lossPartBP>10000 then none
 else some (if ownerManagement f then f.profitPartBP else 0)
theorem partners_proportion (f : OwnsFirm) (n : Nat) :
 attributedBusiness f=some n ↔ f.profitPartBP≤10000 ∧ f.lossPartBP≤10000 ∧
 n=(if f.managerEntireTwelve ∧ f.generalPartner ∧ min f.profitPartBP f.lossPartBP≥1000 ∧
       min 5000000 f.netWorth ≤ 10*f.cashPlusOtherFMV then f.profitPartBP else 0) := by
 simp [attributedBusiness,ownerManagement,corporatePartner];grind
-- OR of independent exceptions. §469(h)(4) tests activity
-- independently of §465 even for a business excluded under (iv).
structure Employment where
 bank581or591 : Bool
 ordinaryGross : Nat
 excluded103 : Nat
 direct162and404 : Nat
 disallowedOwnerFamilyCompensation : Nat
 interest163or591ToDepositors : Nat
 insuranceBusinessAnd816IgnoringUnearned : Bool
 activeBusiness : Bool
 employeeManagerEntireTwelve : Bool
 attributedPartnerManager : Bool
 eligibleNonownerEmployeesThroughout : Nat
 equipmentLeasing : Bool
 mediaAssets : Bool
 fullyExposed : Bool
 licensedBroadcast : Bool
 deriving Repr,FromJson,ToJson
def staff (x : Employment) : Staff :=
 ⟨x.activeBusiness,x.employeeManagerEntireTwelve,x.attributedPartnerManager,x.eligibleNonownerEmployeesThroughout,
  x.ordinaryGross+if x.bank581or591 then x.excluded103 else 0,
  x.direct162and404-x.disallowedOwnerFamilyCompensation+if x.bank581or591 then x.interest163or591ToDepositors else 0,
  x.insuranceBusinessAnd816IgnoringUnearned,excluded x.equipmentLeasing x.mediaAssets x.fullyExposed x.licensedBroadcast⟩
def staffTest (participation : Bool) (x : Employment) :=
 if x.disallowedOwnerFamilyCompensation≤x.direct162and404 then
    some (qualified (staff x) participation) else none
def MinimumStaff (x : Employment) :=
 x.activeBusiness ∧ (x.employeeManagerEntireTwelve ∨ x.attributedPartnerManager) ∧
 3≤x.eligibleNonownerEmployeesThroughout ∧
 (x.insuranceBusinessAnd816IgnoringUnearned ∨
  15*(staff x).grossIncluding103IfBank <
    100*(staff x).expenses162404ExOwnerFamilyPlusBankDepositor163591)
theorem different_tests (participation : Bool) (x : Employment) (v : Bool) :
 staffTest participation x=some v ↔
 x.disallowedOwnerFamilyCompensation≤x.direct162and404 ∧
 (v=true ↔ MinimumStaff x ∧ (participation ∨
          (¬x.equipmentLeasing ∧ (¬x.mediaAssets ∨ x.fullyExposed ∨ x.licensedBroadcast)))) := by
 cases v <;>simp [staffTest,qualified,MinimumStaff,staff,excluded] <;>grind
def jobSite (d : Nat) : Employment :=
 ⟨false,1000000,0,d,0,0,false,true,true,false,3,false,false,false,false⟩
def gp (deposit : Nat) : OwnsFirm := ⟨true,1100,1000,deposit,3000000,true⟩
end TaxLaw.BarrierLaw
