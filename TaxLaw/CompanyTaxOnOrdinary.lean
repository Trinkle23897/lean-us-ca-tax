import TaxLaw.SCompanyCredits
namespace TaxLaw.SubSLaw
open Lean
open California.Enterprise (Minimum minimum)
/-- Only ordinary entity income tax. The company is independently
    liable for any applicable special taxes. Amounts for line 16
    come from the taxable BIG and the excess-income worksheet.
    This amount is *before* entity credits. -/
structure OrdinaryS where
 financial : Bool
 status : Minimum
 residentBusinessOrOtherCaliforniaSource : Bool
 income : Int
 deductionWhenBIGTaxImposed : Nat
 deductionWhenExcessTaxImposed : Nat
 deriving Repr,ToJson,FromJson
def caTaxable (q : OrdinaryS) :=
 (q.income-q.deductionWhenBIGTaxImposed-q.deductionWhenExcessTaxImposed).toNat
def ordinaryS (ca : Bool) (q : OrdinaryS) :=
 let caLiable:=ca && q.residentBusinessOrOtherCaliforniaSource && q.status != .exempt
 if caLiable then
  let r:Nat:=if q.financial then 350 else 150
  let tax:=max (minimum q.status) (California.portion (caTaxable q) r)
  (r,caTaxable q,tax.toNat)
 else (0,0,if ca then (minimum q.status).toNat else 0)
def SubjectAsS (ca : Bool) (q : OrdinaryS) (v : Nat × Nat × Nat) :=
 if ca ∧ q.residentBusinessOrOtherCaliforniaSource ∧ q.status≠.exempt then
  v.1=150+(if q.financial then 200 else 0) ∧ v.2.1=caTaxable q ∧
  v.2.2=(max (if q.status=.franchise then 800 else 0)
              (California.portion v.2.1 v.1)).toNat
 else v=(0,0,if ca ∧ q.status=.franchise then 800 else 0)
theorem exempt_except_here (ca : Bool) (q : OrdinaryS) (v : Nat × Nat × Nat) :
 some (ordinaryS ca q)=some v ↔ SubjectAsS ca q v := by
 rcases v with ⟨a,b,c⟩
 have m:minimum q.status=(if q.status=.franchise then 800 else 0):=by cases q.status <;>rfl
 cases ca <;>cases h:q.financial <;>simp [SubjectAsS,ordinaryS,h,m] <;>grind
def caS (x : SoleS) : OrdinaryS :=
 ⟨false,.franchise,true,(x.businessProfitBeforeFranchise:Int)-(rental (activeCompany x)).deducted,0,0⟩
theorem complete_levy (x : SoleS) :
  (ordinaryS true (caS x)).2.2=ownLevy x ∧ (ordinaryS false (caS x)).2.2=0 := by
 simp [ordinaryS,caS,caTaxable,ownLevy,California.Enterprise.sCorporate,
    California.portion,California.pos,California.nearest]
 have cut (a b : Nat) : ((a-b:Nat):Int)=max 0 ((a:Int)-b):=by omega
 rw [cut]
inductive Incorporation where
 | outsideSubchapter | disapplied | stateException | federalAsAdopted
 deriving Repr,DecidableEq,ToJson
def presentS := [1361,1362,1363,1366,1367,1368,1371,1372,1373,1374,1375,1377,1378,1379]
/-- The flag concerns the *proposition* being incorporated. Must
    check the adopted annual version and other state provisions. -/
def adoption (x : Nat × Option Bool) : Option Incorporation :=
 if !presentS.contains x.1 then some .outsideSubchapter else
 if [1373,1379].contains x.1 then some .disapplied else
 x.2.map fun other=>if other then .stateException else .federalAsAdopted
theorem federal_default (x : Nat × Option Bool) (v : Incorporation) :
 adoption x=some v ↔
 (x.1∉presentS ∧ v=.outsideSubchapter) ∨
 (x.1∈presentS ∧ ((x.1=1373 ∨ x.1=1379) ∧ v=.disapplied ∨
   (x.1≠1373 ∧ x.1≠1379 ∧
   ((x.2=some true ∧ v=.stateException) ∨ (x.2=some false ∧ v=.federalAsAdopted))))) := by
 rcases x with ⟨n,k⟩
 cases k <;>simp [adoption] <;>grind
end TaxLaw.SubSLaw
