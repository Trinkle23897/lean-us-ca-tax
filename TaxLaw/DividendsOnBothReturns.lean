import TaxLaw.DividendBeforeSale
namespace TaxLaw.ReplacementLaw
open Lean
open Disposition (ShareAdjustment)
structure CorporateTax where
 usDeduction : DRD.Portion
 usStock : ShareAdjustment
 caStock : ShareAdjustment
 addedUS : Int
 addedCA : Int
 both : Corp.Both
 deriving Repr,ToJson
def entity (q : CorporateLot) (u c : ShareAdjustment) : Corp.Corporation2025 :=
 {Cases.company with
    operatingProfit:=q.other2025ProfitAllInCalifornia,
    federalAdjustment:=contribution false q u,stateAdjustmentBeforeSourcing:=contribution true q c}
def enoughIncome (q : CorporateLot) (p : DRD.Portion) (v : Corp.Both) :=
 let t:=v.federal.beforeLoss+(p.available:Int)
 let b:=(q.other2025ProfitAllInCalifornia:Int) - v.caTaxDeductibleFederally+
         q.cashDividend+q.netSaleProceeds-q.commonBasis
 -- Check §246(b) with and without the §1059 adjustment. Do not
 -- assume a full deduction where the two tests could interact.
 DRD.ordinaryLimit t (qualifies q) p==(false,p.available) &&
 DRD.ordinaryLimit b (qualifies q) p==(false,p.available) &&
 v.netTax==v.federal.netTax+v.california.tax
def cashIssuer (q : CorporateLot) : Except String CorporateTax := do
 if !validDividend q then throw "Verify date, all-cash dividend, holding, basis and homogeneous common stock."
 let some a:=candidate (qualifies q) | throw "Check domestic deduction and financing."
 let some u:=adjustStock false (ordinaryFacts q) | throw "Review federal stock adjustment."
 let some c:=adjustStock true (ordinaryFacts q) | throw "Review California stock adjustment."
 let v ← Corp.calculate (entity q u c)
 if !enoughIncome q a v then throw "Resolve §246(b), NOL and basis together before using this case."
 return ⟨a,u,c,contribution false q u,contribution true q c,v⟩
def TwoReturns (q : CorporateLot) (r : CorporateTax) :=
 validDividend q ∧ ComesFirst (qualifies q) r.usDeduction ∧
 Consequence false (ordinaryFacts q) r.usStock ∧ Consequence true (ordinaryFacts q) r.caStock ∧
 r.addedUS=contribution false q r.usStock ∧ r.addedCA=contribution true q r.caStock ∧
 Corp.calculate (entity q r.usStock r.caStock)=.ok r.both ∧ enoughIncome q r.usDeduction r.both ∧
 r.addedUS+(if r.usStock=.unchanged then (r.usDeduction.available:Int) else 0)=r.addedCA
set_option maxRecDepth 6000 in
theorem two_taxable_amounts (q : CorporateLot) (v : CorporateTax) :
 cashIssuer q=.ok v ↔ TwoReturns q v := by
 constructor
 · intro k
   cases h:validDividend q <;>simp [cashIssuer,h] at k
   · cases k
   cases d:candidate (qualifies q) <;>simp [d] at k
   cases u:adjustStock false (ordinaryFacts q) <;>simp [u] at k
   cases c:adjustStock true (ordinaryFacts q) <;>simp [c] at k
   rename_i dom us ca
   cases g:Corp.calculate (entity q us ca) <;>simp only [g,Bind.bind,Except.bind] at k
   · cases k
   rename_i y
   split at k
   · cases k
   have ok:enoughIncome q dom y:=by grind
   cases k
   have a:=(domestic_percentage ..).mp d
   have f:=(basis_or_gain ..).mp u
   have b:=(basis_or_gain ..).mp c
   refine ⟨h,a,f,b,rfl,rfl,g,ok,?_⟩
   change contribution false q us + _=contribution true q ca
   rw [contribution_once false q us f,contribution_once true q ca b]
   have z:allowedDividend true (ordinaryFacts q)=0:=rfl
   have n:allowedDividend false (ordinaryFacts q)=dom.available:=congrArg (·.available) a.2.1.symm
   simp only [z,n,ite_self,Int.natCast_zero,Int.sub_zero]
   split <;>omega
 · cases v
   simp only [TwoReturns]
   rintro ⟨h,d,u,c,rfl,rfl,g,t,_⟩
   have a:=(domestic_percentage ..).mpr d
   have f:=(basis_or_gain ..).mpr u
   have s:=(basis_or_gain ..).mpr c
   simp only [cashIssuer,h,Bool.not_true,Bool.false_eq_true,↓reduceIte,a,f,s,g,t,Bind.bind,Except.bind]
   rfl
def afterSale (q : CorporateLot) :=
 (cashIssuer q).toOption.map fun v=>(v.usDeduction.available,retained q v.usStock,retained q v.caStock,
    v.addedUS,v.addedCA,v.both.federal.netTax,v.both.california.tax)
def excessCash : CorporateLot:={commonExample 0 with commonBasis:=40000,netSaleProceeds:=140000}
def anniversaryBefore (day : Nat):CorporateLot:={commonExample 0 with acquired:=⟨2023,8,day⟩}
def combinedDividends (offsetDays : Nat) :=
 let a:=ordinaryFacts (commonExample 0)
 {a with cash:=65000,grossInclusion:=65000,otherExDates:=[(a.exDay+offsetDays,35000)]}
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 43000 in
set_option synthInstance.maxSize 11800 in
theorem reinclusion_on_disposal :
  afterSale (commonExample 0)=some (65000,(935000,0),(1000000,0),200000,200000,172292,79560) ∧
  afterSale (commonExample 1)=some (65000,(1000001,0),(1000001,0),134999,199999,158642,79560) ∧
  afterSale excessCash=some (65000,(0,25000),(40000,0),200000,200000,172292,79560) ∧
  afterSale (anniversaryBefore 4)=afterSale (commonExample 0) ∧
  (afterSale (anniversaryBefore 3)).map (·.2.1)=some (1000000,0) ∧
  exceeds false (combinedDividends 84) ∧ ¬exceeds false (combinedDividends 85) := by decide +kernel
end TaxLaw.ReplacementLaw
