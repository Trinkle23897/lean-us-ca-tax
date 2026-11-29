import TaxLaw.EmploymentInDesignatedAreas
import TaxLaw.HousingClaims
namespace TaxLaw.StockExclusionLaw
open Lean
/-- Worksheet B lines 7 and 8 after preventing double recognition.
    Under TD 9945 the reporting owner attaches the worksheet
    with Tables 1 and 2 even if neither 8949 adjustment is needed. -/
abbrev Rows := (Nat × Nat) × (Nat × Nat)
def lines (q : Nat × Nat) : Option Rows :=
 let total:=q.1+q.2
 if total=0 then none else some ((total,0),(0,total))
def Letters (x : Nat × Nat) : Option Rows → Prop
 | none =>x.1=0 ∧ x.2=0
 | some (st,lt)=>x.1+x.2>0 ∧ st.1=x.1+x.2 ∧ st.2=0 ∧ lt.1=0 ∧
    ((st.1:Int)-st.2)+((lt.1:Int)-lt.2)=0
theorem matched_lines (q : Nat × Nat) (v : Option Rows) :
 some (lines q)=some v ↔ Letters q v := by
 cases v with
 | none=>simp [lines,Letters]
 | some v=>rcases v with ⟨⟨a,b⟩,⟨c,d⟩⟩;simp [lines,Letters];grind

/-- Under §1202(h)(3), first establish the applicability and
    extent of the similar rules prescribed under §1244(d)(2).
    This question never waives the separate active-business test. -/
def fExchange (q : Option Bool × Bool × Bool × Bool) :=
 q.1.map (fun provided=> provided && q.2.1 && (q.2.2.1 || q.2.2.2))
theorem same_basis_or_form (q : Option Bool × Bool × Bool × Bool) (v : Bool) :
 fExchange q=some v ↔ q.1.isSome ∧
    (v=true ↔ q.1=some true ∧ q.2.1 ∧ (q.2.2.1 ∨ q.2.2.2)) := by
 cases v <;>cases h:q.1 <;> simp [fExchange,h,and_assoc] <;>grind

def preference (x : Holdings) (v : Parts) : FinancingLaw.OtherPreferences :=
 ⟨[],0,false,x.first.issued,v.excluded⟩
def OldStockAMT (x : Holdings) (v : Parts) :=
 FinancingLaw.Gives .prefs (.extractive (preference x v)) (.extractive (0,0,v.form6251Line2h))
theorem separate_rule_57 (x : Holdings) (v : Parts) (h : annual false x=some v) :
 OldStockAMT x v := by
 have b:=((one_annual_limit ..).mp h).2.2.1
 apply (FinancingLaw.entered ..).mpr
 have amt:FinancingLaw.scatteredPreferences (preference x v)=(0,0,v.form6251Line2h):=by
   simp [b,FinancingLaw.scatteredPreferences,preference,part,withStock,splitSale,QSBS.split]
 exact FinancingLaw.liftRule .extractive (congrArg some amt)
end TaxLaw.StockExclusionLaw
