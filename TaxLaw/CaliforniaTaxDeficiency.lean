import TaxLaw.WrittenProtest
import TaxLaw.EarlyIncomeDates
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean

inductive PrepaymentBasis where
  | gross (tax : Nat)
  | net (balance : Int) (estimated withholding19002 : Nat)
  deriving Repr, ToJson, FromJson
def taxBeforeAdvances : PrepaymentBasis → Option Nat
  | .gross tax => some tax
  | .net balance estimated wages =>
    let tax := balance + estimated + wages
    if tax ≥ 0 then some tax.toNat else none
inductive RebateBasis where
  | taxRecalculated (imposed shownAndAssessed : Nat)
  | duplicatePayment | other
  deriving Repr, ToJson, FromJson
structure RepaymentReason where
  -- Only this portion of a prior abatement, credit, refund or repayment.
  amount : Nat
  reason : RebateBasis
  deriving Repr, ToJson, FromJson
def includeRebate (previous : Nat) (r : RepaymentReason) :=
  match r.reason with
  | .taxRecalculated imposed total =>
    if imposed + previous < total then previous + r.amount else previous
  | _ => previous
structure DeficiencyAccount where
  part : Nat
  imposed : PrepaymentBasis
  shownOnControllingReturn : Option PrepaymentBasis
  priorDeficiencyAssessments : Nat
  priorDeficiencyCollectionsWithoutAssessment : Nat
  repaymentsInOrder : List RepaymentReason
  deriving Repr, ToJson, FromJson
def deficiencyFigures (q : DeficiencyAccount) : Option Sanctions.TaxFigures := do
  guard (q.part == 10 || q.part == 11)
  let imposed ← taxBeforeAdvances q.imposed
  let shown ← taxBeforeAdvances (q.shownOnControllingReturn.getD (.gross 0))
  let prior := q.priorDeficiencyAssessments + q.priorDeficiencyCollectionsWithoutAssessment
  let rebates := q.repaymentsInOrder.foldl includeRebate 0
  return ⟨imposed,shown,prior,rebates⟩
def californiaDeficiency (q : DeficiencyAccount) :=
  (deficiencyFigures q).map Disputes.taxDifference
def deficiencyAmountRows (src : String) (q : DeficiencyAccount) : Plan Effect :=
  let figures := deficiencyFigures q
  let known := figures.isSome
  let f := figures.getD ⟨0,0,0,0⟩
  let amount (cents : Nat) := [clause known False (Effect.cents cents)]
  ⟨src,[
    [clause known False (.instruction "Part 10 or 11 tax imposed less tax shown and previous deficiencies, net of rebates. Take the positive excess."),
     clause known False (.cents (Disputes.taxDifference f)),
     clause (!known && [10,11].contains q.part) False (.review "Reconcile gross tax with the net balance and advance payments.")],
    amount (f.shown+f.previouslyAssessedOrCollectedNotShown), amount f.shown,
    amount f.previouslyAssessedOrCollectedNotShown, amount f.rebate,
    directRow known "Use subdivision (b) to define the gross tax and eligible rebates.",
    directRow known "Determine both imposed and reported taxes without subtracting estimated payments or §19002 withholding." ++ amount f.required,
    directRow known "Include only repayment portions based on tax being lower than reported plus previous deficiencies minus earlier rebates."]⟩
def deficiencyExample : DeficiencyAccount :=
  ⟨10,.net (-500) 10000 500, some (.gross 9000),500,100,
   [⟨100,.taxRecalculated 9500 9600⟩,⟨100,.taxRecalculated 9500 9600⟩,⟨350,.duplicatePayment⟩]⟩
theorem rebate_depends_on_ground_and_order :
    californiaDeficiency deficiencyExample = some 500 ∧
    californiaDeficiency {deficiencyExample with imposed := .gross 10000} = some 500 ∧
    californiaDeficiency {deficiencyExample with repaymentsInOrder := []} = some 400 ∧
    californiaDeficiency {deficiencyExample with imposed := .net (-500) 300 0} = none :=
    by decide +kernel
end TaxLaw.StateProcedureLaw
