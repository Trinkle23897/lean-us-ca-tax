import TaxLaw.TwoCarePeriods
import TaxLaw.CompensationReturn
import TaxLaw.Households
namespace TaxLaw.DefinitionLaw
open Lean
/-- Synthetic single full-year CA resident using standard deductions.
    No children, credits other than exemptions, other income, income
    adjustments, or tax preferences. Keep MAGI below §1411 threshold. -/
structure WorkingHolder where
  yearEndAge : Nat
  annualWagesAndMedicareWages : Nat
  theseIndividualAssumptionsVerified : Bool
  deriving Repr,ToJson,FromJson
structure Additions where
  grossUS : Nat
  grossCA : Nat
  extraUS : Nat
  extraCA : Nat
  deriving Repr,DecidableEq,ToJson
def policyScope (h : WorkingHolder) (q : Additions) :=
 h.theseIndividualAssumptionsVerified && h.yearEndAge≥25 && h.yearEndAge<65 &&
 h.annualWagesAndMedicareWages≥65000 && h.annualWagesAndMedicareWages+max q.grossUS q.grossCA<200000
def twoSheets (x : WorkingHolder) (part : Additions) : Personal.Input :=
 let r:=Cases.baseline
 let s:=r.base.california
 let h:={r.base.household with head:={age:=x.yearEndAge}, wages:=x.annualWagesAndMedicareWages,otherIncome:=part.grossUS}
 let c:={s with adjustments:=Personal.supportAdjustment s.adjustments ((part.grossCA:Int)-part.grossUS),
                 otherTax63:=part.extraCA}
 {r with base:={r.base with household:=h,california:=c}}
def checkedAmounts (h : WorkingHolder) (q : Additions) (r : Personal.Output) :=
  r.federal.line.agi==((h.annualWagesAndMedicareWages+q.grossUS:Nat):Int) &&
  r.california.worldAGI==((h.annualWagesAndMedicareWages+q.grossCA:Nat):Int) &&
  r.california.otherTaxes==(q.extraCA:Int)
def policyReturn (h : WorkingHolder) (q : Additions) : Except String Personal.Output := do
 if !policyScope h q then throw "Confirm simple 2025 single resident return, wages, age and no items omitted. Review NIIT if modified AGI reaches $200,000."
 let t ← Personal.calculate (twoSheets h q)
 if !checkedAmounts h q t then throw "Review additional state tax and inclusion in both returns."
 return Remuneration.schedule2 t q.extraUS
def OnTwoReturns (h : WorkingHolder) (q : Additions) (v : Personal.Output) :=
 policyScope h q ∧ (∃ t,Personal.calculate (twoSheets h q)=.ok t ∧
      checkedAmounts h q t ∧ v=Remuneration.schedule2 t q.extraUS) ∧
 v.netTax=v.federal.line.netTax+v.california.netTax ∧
 v.federal.line.agi=(h.annualWagesAndMedicareWages:Int)+q.grossUS ∧
 v.california.worldAGI=(h.annualWagesAndMedicareWages:Int)+q.grossCA ∧
 v.california.otherTaxes=q.extraCA
theorem medical_included_once (h : WorkingHolder) (q : Additions) (v : Personal.Output) :
 policyReturn h q=.ok v ↔ OnTwoReturns h q v := by
 constructor
 · intro ok
   cases k:policyScope h q <;> simp [policyReturn,k] at ok
   · cases ok
   cases r:Personal.calculate (twoSheets h q) <;>simp only [r,Bind.bind,Except.bind] at ok <;>try contradiction
   rename_i t
   cases a:checkedAmounts h q t <;>simp [a] at ok <;>try contradiction
   cases ok
   obtain ⟨p,_,c⟩:=Personal.selected_return _ _ r
   have eq:=Personal.net_balance (twoSheets h q) p
   rw [c] at eq
   refine ⟨k,⟨t,r,a,rfl⟩,(Remuneration.tax_balance _ _ eq).1,?_⟩
   simpa [Remuneration.schedule2,checkedAmounts,and_assoc] using a
 · rintro ⟨k,⟨t,r,a,rfl⟩,_⟩
   simp [policyReturn,k,r,a,Bind.bind,Except.bind];rfl
end TaxLaw.DefinitionLaw
