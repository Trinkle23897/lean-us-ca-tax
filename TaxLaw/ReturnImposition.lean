import TaxLaw.TitleCasesValid
namespace TaxLaw.Assess
open Lean
open California
open TaxCode.Individual (Filing Household)
-- The world column sets the rate. The actual taxable column is
-- also the unindexed §17043 base. These are Form 540/540NR rules.
def worldQuery (f : Filing) (addr : Residence) (ti stateTI : Int) : Taxable.StateQuery :=
    .individual f ti.toNat (addr.source?.map fun _ => stateTI.toNat)
theorem allocated_tax (f : Filing) (addr : Residence) (a d i m t : Int) :
    let world := pos (a-d)
    let v := allocate addr a d (regularTax f world) i m t
    (0 < world ∨ v.taxable ≤ 0) → Gives .incomeTax (.rates (worldQuery f addr world v.taxable)) (.rates (.regularDollars v.regular)) := by
  dsimp only
  intro ok
  rw [accepted]
  refine ⟨_,?_,rfl⟩
  have nonneg (z : Int) : ((pos z).toNat:Int) = pos z := by unfold pos;omega
  rw [←ruling_by_branch]
  cases addr <;> simp [worldQuery,Residence.source?,rateDecision,Taxable.inCalifornia,allocate,nonneg,Taxable.caRateAmount] at * <;> omega

def stateReturnCodes := [Code.incomeTax,.stateTable,.healthTax,.jointRate]
def LineRules (f : Filing) (loc : Residence) (a : StateLine) :=
  ((0 < a.worldTaxable ∨ a.source.taxable ≤ 0) →
    Gives .incomeTax (.rates (worldQuery f loc a.worldTaxable a.source.taxable)) (.rates (.regularDollars a.source.regular))) ∧
  (1 ≤ a.worldTaxable → a.worldTaxable ≤ 100000 →
     Gives .stateTable (.table ⟨{},f,a.worldTaxable,a.itemizing,false⟩)
         (.table (.assigned "CA:17041" (some a.worldRegular)))) ∧
  (∃ v, Gives .healthTax (.surcharge ⟨20250101,a.source.taxable,[],true⟩) (.surcharge v) ∧
     (v.map Imposition.StateEffect.dollarsOn540).getD 0 = a.behavioralHealthTax) ∧
  ((f = .mfj ∨ f = .qss) → ∃ j, Gives .jointRate (.split ⟨f,a.worldTaxable.toNat⟩) (.joint (some j)) ∧
      j.on2025FormInDollars = a.worldRegular)
theorem health_on_line (t : Int) :
   ∃ v, Gives .healthTax (.surcharge ⟨20250101,t,[],true⟩) (.surcharge v) ∧
      (v.map Imposition.StateEffect.dollarsOn540).getD 0 = behavioralHealth t := by
  refine ⟨Imposition.stateTax ⟨20250101,t,[],true⟩,?_,?_⟩
  · rw [accepted];exact ⟨_,(add_after_credits ..).1 rfl,rfl⟩
  · by_cases k : t ≤ 1000000 <;> simp [Imposition.stateTax,Imposition.triggered,show (1000000 < t) ↔ ¬ t ≤ 1000000 by omega,k]
    exact (health_zero t k).symm
theorem on_return_lines (h : Household) (c : Facts) (agi ss : Int) (choice : Option Bool)
    (noChild : c.child = none) (noElections : c.parent3803 = []) :
    LineRules h.filing c.residence (individual h c agi ss choice) := by
   let a := individual h c agi ss choice
   have d : a.worldTaxable = pos (a.worldAGI-a.deduction) := rfl
   have e : (a.worldTaxable.toNat : Int) = a.worldTaxable := by rw [d];unfold pos;omega
   have w : a.worldRegular = regularTax h.filing a.worldTaxable := by
       simp only [a,individual,noChild,noElections,List.filterMap_nil,List.map_nil,List.sum_nil,Int.add_zero]
   change LineRules _ _ a
   refine ⟨?_,?_,health_on_line _,?_⟩
   · let amtItem := if a.itemizing then a.itemizedDeduction.forAMT else 0
     let tmt := tentative h.filing a.worldAMTI c.preferences.limitedChildEarnings
     have b : a.source = allocate c.residence a.worldAGI a.deduction a.worldRegular amtItem a.worldAMTI tmt := rfl
     rw [b,w,d]; exact allocated_tax h.filing c.residence a.worldAGI a.deduction amtItem a.worldAMTI tmt
   · intro lo hi
     rw [accepted]
     refine ⟨_,?_,rfl⟩
     have printed := ftb_table_every_dollar h.filing a.worldTaxable lo hi
     simp [TaxTableRule,StatutoryBar,AnnualUse,TableReading.published,w,printed,lo,hi]
   · intro jointly
     let j : JointAmount := ⟨h.filing,a.worldTaxable.toNat⟩
     have t : (jointTaxes j).isSome := by simp [jointTaxes,j,jointly]
     obtain ⟨v,k⟩ := Option.isSome_iff_exists.mp t
     refine ⟨v,?_,?_⟩
     · rw [accepted];exact ⟨_,(split_before_rounding j _).1 (congrArg some k),rfl⟩
     · simp [jointTaxes,j,jointly,e,←w] at k;rw [←k]
end TaxLaw.Assess
