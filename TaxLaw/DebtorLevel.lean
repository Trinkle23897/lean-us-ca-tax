import TaxLaw.FarmOrBusiness
namespace TaxLaw.ExclusionLaw
open Lean
-- S corporation figure concerns disallowance under §1366(d)(1)
-- allocated outside §108(a)(1)(D), for §108(b)(2)(A).
inductive AccountLevel
 | partner | sCompany (suspendedLossOtherThanD : Nat)
 | bankruptcy7or11Under1398 (propertyToDebtorFor1017 : Bool)
 | other
 deriving Repr, ToJson, FromJson
inductive Application
 | partnerABCG
 | corporateABCGexcludeFrom1366andIgnore1367b2 (additionalNol : Nat)
 | estateForB1andB5
 | individualForTransferred1017
 | taxpayer
 deriving DecidableEq,Repr,ToJson
def level : AccountLevel → Application
 | .partner => .partnerABCG
 | .sCompany n => .corporateABCGexcludeFrom1366andIgnore1367b2 n
 | .bankruptcy7or11Under1398 true => .individualForTransferred1017
 | .bankruptcy7or11Under1398 false => .estateForB1andB5
 | .other => .taxpayer
theorem proper_party (p : AccountLevel) (v : Application) :
 some (level p)=some v ↔ (match v with
  | .taxpayer => p=.other
  | .individualForTransferred1017 => p=.bankruptcy7or11Under1398 true
  | .estateForB1andB5 => p=.bankruptcy7or11Under1398 false
  | .corporateABCGexcludeFrom1366andIgnore1367b2 k => p=.sCompany k
  | .partnerABCG => p=.partner) := by
 cases p <;> cases v <;> simp [level] <;> grind

-- Both the event and the tax year matter. A grandfathered
-- reorganization blocks the 2002 amendment alone.
structure CompanyPeriod where
 fromDate : California.Date
 toDate : California.Date
 discharge : California.Date
 pursuantToBankruptcyPlanFiled : Option California.Date
 deriving Repr,ToJson,FromJson
def withinYear (x : CompanyPeriod) :=
 x.fromDate.valid && x.toDate.valid && x.discharge.valid &&
 x.fromDate.stamp≤x.discharge.stamp && x.discharge.stamp≤x.toDate.stamp &&
 x.pursuantToBankruptcyPlanFiled.all (fun d=>d.valid && d.stamp≤x.discharge.stamp)
def amendments (x : CompanyPeriod) : Option (Bool × Bool) :=
 if withinYear x then
   let old := x.pursuantToBankruptcyPlanFiled.any (fun d=>d.stamp≤20011011)
   some (decide (x.fromDate.stamp≥19960101),
         x.discharge.stamp>20011231 && !(old && x.discharge.stamp<20020301))
 else none
theorem sameAnswer (v b : Bool) : b=v ↔ (v=true ↔ b=true) := by cases v <;> cases b <;> simp

theorem timing24307 (x : CompanyPeriod) (v : Bool × Bool) :
 amendments x=some v ↔ withinYear x ∧
 (v.1=true ↔ 19960101≤x.discharge.stamp ∧ 19960101≤x.fromDate.stamp) ∧
 (v.2=true ↔ 20011231<x.discharge.stamp ∧ 20011231<x.toDate.stamp ∧
     (x.discharge.stamp<20020301 →
         x.pursuantToBankruptcyPlanFiled.all (fun d=>d.stamp>20011011))) := by
 rcases v with ⟨a,b⟩
 cases o : x.pursuantToBankruptcyPlanFiled <;> simp [amendments,withinYear,o,sameAnswer a,sameAnswer b] <;> grind
def transitionCOD (filedDay : Nat) : CompanyPeriod :=
 ⟨⟨2001,7,1⟩,⟨2002,6,30⟩,⟨2002,2,28⟩,some ⟨2001,10,filedDay⟩⟩

-- §108(e)(4), also incorporated by (i)(5)(A).
inductive FamilyTie
 | spouse | child | grandchild | parent | spouseOfChild | spouseOfGrandchild | other
 deriving Repr,DecidableEq,ToJson,FromJson
def familyMember (x : FamilyTie) := x != .other
theorem family_for_debt (x : FamilyTie) (v : Bool) :
 some (familyMember x)=some v ↔ (v=true ↔
  x ∈ [.spouse,.child,.grandchild,.parent,.spouseOfChild,.spouseOfGrandchild]) := by
 cases x <;> simp [familyMember,sameAnswer v]
structure Relationship where
 related267bOr707b1WithModifiedFamily : Bool
 commonEmployer414bOrC : Bool
 deriving Repr, ToJson, FromJson
def connected (x : Relationship) :=
 x.related267bOr707b1WithModifiedFamily || x.commonEmployer414bOrC
structure TransferDebts where
 transferor : Relationship
 buyer : Relationship
 regulationCoveredAcquisitionOutstandingDebt : Bool
 deriving Repr,ToJson,FromJson
def reacquired (p : TransferDebts) :=
 connected p.buyer && !connected p.transferor && p.regulationCoveredAcquisitionOutstandingDebt
theorem deemed_debtor (x : TransferDebts) (v : Bool) :
 some (reacquired x)=some v ↔ (v=true ↔ x.regulationCoveredAcquisitionOutstandingDebt ∧
 ¬x.transferor.related267bOr707b1WithModifiedFamily ∧ ¬x.transferor.commonEmployer414bOrC ∧
 (x.buyer.related267bOr707b1WithModifiedFamily ∨ x.buyer.commonEmployer414bOrC)) := by
 simp [reacquired,connected]; grind
end TaxLaw.ExclusionLaw
