import TaxLaw.RealtyInTwoStates
import TaxLaw.ShareLimitsOn1040
namespace TaxLaw.ExchangeGainLaw
open Lean
open California (Residence)
def prepare (q : Follow) (n : Nat) :=
 let w:=StockExclusionLaw.worker (grossPay q)
 let src:California.Source:=⟨herePay q+withinState q,0⟩
 let loc:=if n=365 then Residence.resident else if n=0 then .nonresident src else .partYear src
 let h:={w.base.household with longTermGains:=(gain q:Int)}
 let s:={w.base.california with residence:=loc}
 {w with base:={w.base with household:=h,california:=s}}
def prorateCredit (p : Follow) (days : Nat) (a : Personal.Output) : Claimed :=
 let c:=a.california
 let e:=California.exemption (prepare p days).base.household false a.federal.line.agi
 ⟨.normal,e.toNat,c.source.taxable.toNat,c.worldTaxable.toNat⟩
def beforeLimit (p : Follow) (n : Nat) (r : Personal.Output) :=
 ((limitClaim (prorateCredit p n r)).bind id).map (fun a=>min (a:Int) r.california.source.regular)

def comparisons (p : Follow) (n : Nat) (r : Personal.Output) :=
 let y:=yearSources p n
 let c:=r.california
 StockExclusionLaw.checked (grossPay p) (gain p) (gain p) r &&
   c.deduction==(y.allowedWorldDeductions17073:Int) && c.source.agi==hereAGI y &&
   (n==365 ||
     (column .totalTaxable y==some c.worldTaxable && allowable y==some c.source.deduction &&
        beforeLimit p n r==some c.exemptionCredit))
structure Outcome where
 previous : Disposition.Book
 daysResident : Nat
 residentAtClosing : Bool
 domesticGain : Nat
 taxedHere : Nat
 reportThisYear : Disposition.Form
 owner : Personal.Output
 deriving Repr,ToJson
def formed (p : Follow) (n : Nat) (r : Personal.Output) : Outcome :=
 ⟨oldBook p,n,(sites p).residentAtSale,gain p,withinState p,lastReport (sites p),r⟩
def laterSale (x : Follow) : Except String Outcome := do
 let some n:=MoveLoss.residenceDays x.change | throw "Verify dates of California residency."
 if !consistent x n then throw "Verify the 2024 land exchange, deferred basis, 2025 closing and residency periods."
 let r←Personal.calculate (prepare x n)
 if !comparisons x n r then throw "Reconcile gains, taxable income, deductions and credit proration on Forms 540NR and 1040."
 return formed x n r
def Reported (p : Follow) (r : Outcome) :=
 MoveLoss.residenceDays p.change=some r.daysResident ∧ consistent p r.daysResident ∧
 Personal.calculate (prepare p r.daysResident)=.ok r.owner ∧
 comparisons p r.daysResident r.owner ∧ r=formed p r.daysResident r.owner
theorem closes (p : Follow) (r : Outcome) :
 laterSale p=.ok r ↔ Reported p r := by
 constructor
 · intro h
   cases q:MoveLoss.residenceDays p.change <;>simp [laterSale,q] at h
   rename_i n
   cases t:consistent p n <;>simp [t] at h
   · cases h
   cases a:Personal.calculate (prepare p n) <;>simp only [a,Bind.bind,Except.bind] at h
   · cases h
   rename_i x
   split at h
   · cases h
   have b:comparisons p n x:=by grind
   cases h;exact ⟨q,t,a,b,rfl⟩
 · rintro ⟨q,t,a,b,c⟩
   simp only [laterSale,q,t,Bool.not_true,Bool.false_eq_true,↓reduceIte,a,Bind.bind,Except.bind,b]
   rw [←c];rfl
def texas (proceeds : Nat) : Follow :=
 ⟨realEstate 15,⟨95000,80000,0,0,0,0,0,0,0⟩,true,false,proceeds,⟨2025,9,2⟩,
    .noResidence,0,0,80000,true⟩
def nevada : Follow :=
 {texas 130000 with money:={ (texas 130000).money with newValue:=90000},exchangedFromCA:=false,newLandHere:=true}
def kansas (day : Nat) : Follow :=
 {nevada with money:={nevada.money with newValue:=92000},netResalePrice:=120000,
              change:=.arrive ⟨2025,9,day⟩,wagesDuringResidence:=26000,outsideWagesWhenAway:=54000}
def totals (p : Follow) := (laterSale p).toOption.map fun r=>
 let c:=r.owner.california
 (r.domesticGain,r.taxedHere,c.source.agi,c.source.deduction,c.exemptionCredit,
  r.owner.federal.line.netTax,c.netTax,r.reportThisYear)
end TaxLaw.ExchangeGainLaw
