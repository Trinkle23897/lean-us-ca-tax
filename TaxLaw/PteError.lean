import TaxLaw.PteEligibility
namespace TaxLaw.PteLedger
open Lean
open Quoted
open Lists
/-! The listed reasons must have caused an actual disallowance.
    A bare overpayment or late payment does not establish one. -/
structure Grounds where
  disallowanceEstablished : Bool
  untimelyUnderB : Bool
  overpayment : Bool
  noValidElection : Bool
  excessAfterCreditReduction : Bool
  deriving FromJson,ToJson,Repr

def arithmetic (newer : Bool) (g : Grounds) :=
  g.disallowanceEstablished && (g.untimelyUnderB || g.overpayment || g.noValidElection ||
    (newer && g.excessAfterCreditReduction))

def reasons (g : Grounds) (i : Nat) : List (Nat × Option Bool) :=
  [(i,some g.untimelyUnderB),(i+1,some g.overpayment),(i+2,some g.noValidElection)]

theorem error_old (g : Grounds) : arithmetic false g ↔
    Lists.read (.logic .anyOf) [13,14,15]
        ⟨some g.disallowanceEstablished,.checks (reasons g 13)⟩ =
      .resolved (.test (.condition true)) := by
  simp only [arithmetic,reasons,Bool.false_and,Bool.or_false]
  cases g.disallowanceEstablished <;> cases g.untimelyUnderB <;> cases g.overpayment <;>
    cases g.noValidElection <;> decide +kernel

theorem error_new (g : Grounds) : arithmetic true g ↔
    Lists.read (.logic .anyOf) [14,15,16,17]
      ⟨some g.disallowanceEstablished,
        .checks (reasons g 14 ++ [(17,some g.excessAfterCreditReduction)])⟩ =
      .resolved (.test (.condition true)) := by
  simp only [arithmetic,reasons]
  cases g.disallowanceEstablished <;> cases g.untimelyUnderB <;> cases g.overpayment <;>
    cases g.noValidElection <;> cases g.excessAfterCreditReduction <;> decide +kernel

structure Dispute where
  newerProvision : Bool
  establishedCausesOnly : Bool
  why : Grounds
  resultingExcessTaxDollars : Nat
  stateNoticeMailed : Bool
  deriving Repr,FromJson,ToJson

inductive Action where
  | noInference
  | mathErrorWithout19051Conclusion
  | mayAssessNotDeficiencyNoProtestOnThisNotice (tax : Nat)
  deriving Repr,ToJson,DecidableEq

def effect (d : Dispute) :=
  if d.establishedCausesOnly && arithmetic d.newerProvision d.why then
    if d.stateNoticeMailed && d.resultingExcessTaxDollars > 0 then
      Action.mayAssessNotDeficiencyNoProtestOnThisNotice d.resultingExcessTaxDollars
    else .mathErrorWithout19051Conclusion
  else .noInference

theorem no_disallowance (d : Dispute) (h : d.why.disallowanceEstablished = false) :
    effect d = .noInference := by simp [effect,arithmetic,h]

theorem remedy (d : Dispute) (n : Nat) :
    effect d = .mayAssessNotDeficiencyNoProtestOnThisNotice n ↔
    d.establishedCausesOnly ∧ arithmetic d.newerProvision d.why ∧ d.stateNoticeMailed ∧
      n = d.resultingExcessTaxDollars ∧ 0 < n := by
  simp only [effect,Bool.and_eq_true,decide_eq_true_eq]
  grind
end TaxLaw.PteLedger
