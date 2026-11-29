import TaxLaw.AllocatedDamage
namespace TaxLaw.OrdinaryBase
open Lean
open Personal TaxCode.Individual California
-- Normalization allows a signed *net* ordinary income adjustment
-- while retaining total wages and interest for each credit/NIIT.
def post (x : Personal.Input) (us ca : Int) (interest misc : Nat) :=
  let h := x.base.household
  let c := x.base.california
  let b := {x.base with household := {h with otherIncome := h.otherIncome+us,
                                              taxableInterest := h.taxableInterest+interest},
                         california := {c with adjustments := supportAdjustment c.adjustments (ca-us),
                                                items := {c.items with miscSubjectToFloor := c.items.miscSubjectToFloor+misc}}}
  {x with base := b}

theorem modified_return (x : Personal.Input) (us ca : Int) (int misc : Nat) (agi ss : Int) :
    let y := (post x us ca int misc).base
    y.household.wages = x.base.household.wages ∧
    stateAGI y.household y.california.adjustments (agi+us+int) ss =
      stateAGI x.base.household x.base.california.adjustments agi ss + ca+int ∧
    A.grossIncomeExceptSS y.household =
      A.grossIncomeExceptSS x.base.household+us+int := by
  refine ⟨rfl,?_,?_⟩
  · change stateAGI x.base.household (supportAdjustment x.base.california.adjustments (ca-us)) (agi+us+int) ss = _
    simp only [stateAGI,supportAdjustment]
    omega
  · have q : A.capitalGainLine (post x us ca int misc).base.household =
        A.capitalGainLine x.base.household := rfl
    unfold A.grossIncomeExceptSS
    rw [q]; dsimp only [post]; omega

theorem disjoint_amounts (x : Personal.Input) (p : Prepared) (ite : Bool)
    (reg : x.lumpSum? = none) :
    let h := withScheduleCQbi p.h
    let t := federal x p ite
    let y := A.agiSteps h x.elections.mfsApartAllYear
    t.line.agi + y.sli + y.ira + A.fixedAdjustments h + p.events.excludedWages =
      A.grossIncomeExceptSS h + y.ss := by
  have k : agiSteps x (withScheduleCQbi p.h) = A.agiSteps (withScheduleCQbi p.h) x.elections.mfsApartAllYear := by
    simp only [agiSteps,reg,Benefits.steps]
  have e : (federal x p ite).line.agi = (agiSteps x (withScheduleCQbi p.h)).agi -
    p.events.excludedWages := rfl
  dsimp only
  rw [e,k]
  simp only [A.agiSteps,A.agiBase]
  omega
end TaxLaw.OrdinaryBase
