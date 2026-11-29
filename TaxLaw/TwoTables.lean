import TaxLaw.AmountsReported
namespace TaxLaw.ParentLaw
open Lean
def CorrectStatus (c : Calendar) (b : Bool) (s : Statement) :=
   let t := declarant c b
   Assess.Gives .titleTest (.title t) (.title (entitled c b)) ∧
   Assess.Gives .adoptHead (.headCA t false) (.head ⟨onlyHead c b,true⟩) ∧
   Assess.Gives .marriedTest (.pair t.status) (.married ⟨false,false⟩) ∧
   Assess.Gives .adoptMarried (.pairCA t.status false) (.married ⟨false,false⟩) ∧
   s.filing = (if onlyHead c b then .hoh else .single)
def SeparateTables (s : Statement) :=
  let u := s.assessedTax.us
  let a := s.assessedTax.ca
  let f := s.filing
  Gives .individualTax (.ordinary ⟨f,u.taxable.toNat⟩) (.ordinary u.regular) ∧
  Assess.Gives .usTable (.table ⟨{},f,u.taxable,false,false⟩) (.table (.assigned "US:1" (some u.regular))) ∧
  Assess.Gives .incomeTax (.rates (.individual f a.taxable.toNat none)) (.rates (.regularDollars a.regular)) ∧
  (0 < a.taxable → Assess.Gives .stateTable (.table ⟨{},f,a.taxable,false,false⟩)
                         (.table (.assigned "CA:17041" (some a.regular)))) ∧
  (a.taxable = 0 → a.regular = 0)
theorem rates_on_returns (x : FamilyYear) (b : Bool) (h : ordinaryYear x) :
    CorrectStatus x.family b (forSide x b) ∧ SeparateTables (forSide x b) := by
  obtain ⟨_,ok,limit⟩ := split_check x b h
  obtain ⟨a,g,t,z⟩ := classification_both x.family b ok
  have floor (ca : Bool) (f : TaxCode.Individual.Filing) : 0 < basic ca f := by
    cases ca <;> cases f <;> decide +kernel
  have smaller (ca : Bool) : (billedTax ca x b).taxable < 100000 := by
    have f := floor ca (fileAs x.family b)
    unfold billedTax;dsimp;omega
  let f := fileAs x.family b
  let u := (billedTax false x b).taxable
  let v := (billedTax true x b).taxable
  have ur : (u:Int) < 100000 := by have k := smaller false;omega
  have vr : (v:Int) ≤ 100000 := by have k := smaller true;omega
  refine ⟨⟨a,g,t,z,rfl⟩,?_⟩
  dsimp only [SeparateTables,forSide,assessed,payFederal,payState,federal16,california31,ordinaryUS]
  simp only [Int.toNat_natCast]
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [entered]; rfl
  · rw [Assess.accepted];refine ⟨_,?_,rfl⟩
    change Assess.TaxTableRule false ⟨{},f,u,false,false⟩ (.assigned "US:1" (some (TaxCode.Individual.C.line16Tax f u)))
    simp [Assess.TaxTableRule,Assess.StatutoryBar,Assess.AnnualUse,ur,TableReading.published,
          Printed.federal f u (by omega) ur]
  · rw [Assess.accepted];refine ⟨_,?_,rfl⟩
    apply (Assess.ruling_by_branch _ _).mp
    rfl
  · intro lo
    change (0:Int) < v at lo
    rw [Assess.accepted];refine ⟨_,?_,rfl⟩
    change Assess.TaxTableRule true ⟨{},f,v,false,false⟩ (.assigned "CA:17041" (some (California.regularTax f v)))
    have h1 : (1:Int) ≤ v := by omega
    simp [Assess.TaxTableRule,Assess.StatutoryBar,Assess.AnnualUse,h1,vr,TableReading.published,
          California.ftb_table_every_dollar f v h1 vr]
  · intro k
    change (v:Int) = 0 at k
    change California.regularTax f v = 0
    rw [k]
    cases f <;> decide +kernel
end TaxLaw.ParentLaw
