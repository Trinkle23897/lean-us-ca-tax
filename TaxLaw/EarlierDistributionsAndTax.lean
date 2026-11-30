import TaxLaw.ReadingEveryParagraph
import TaxLaw.SaverCreditClauses
import TaxLaw.DisabilityReturnComparison
import TaxLaw.JointFilingAndWageBill
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
-- Two cohabiting wage earners jointly file in both jurisdictions. Inputs are
-- current qualified Roth IRA contributions and prior distributions. A
-- current-year distribution needs separate income, basis and penalty tests.
structure TwoRoths where
  wages : CodeConstructionLaw.WageJoint
  firstRoth : Nat
  secondRoth : Nat
  earlier : List RetirementCash
  qualifiedOwnedAndNoOtherChanges : Bool
  deriving Repr,ToJson,FromJson

def retirementFacts (x : TwoRoths) (room : Nat) : Contributions :=
  let one := fun (age payment : Nat) => (⟨age,false,0,0,payment,0,0,0⟩ : Saver)
  ⟨.mfj,⟨x.wages.first+x.wages.second,0,0,0⟩,one 36 x.firstRoth,some (one 34 x.secondRoth),
   x.earlier,⟨2026,4,15⟩,room⟩

def twoSavers (x : TwoRoths) : Option AfterCredit := do
  if !x.qualifiedOwnedAndNoOtherChanges || x.earlier.any (·.received.year≥2025) ||
      x.firstRoth > 7000 || x.secondRoth > 7000 ||
      x.firstRoth+x.secondRoth>x.wages.first+x.wages.second ||
      x.wages.first+x.wages.second>79000 then none
  let base := CodeConstructionLaw.jointWages x.wages
  let prior ← (Personal.calculate base).toOption
  let room := prior.federal.line.incomeTaxAfterCredits.toNat
  let data := retirementFacts x room
  let advised ← saverAllowance data
  let offset := PersonalCredit.adjustment8880 (savingContext data)
  let h := {base.base.household with retirementContributions:=x.firstRoth+x.secondRoth}
  let credit := {base.credits with
     spouseSavings := x.secondRoth, headSaverDistributions := offset false, spouseSaverDistributions := offset true}
  let tax ← (Personal.calculate {base with base := {base.base with household:=h}, credits := credit}).toOption
  if prior.federal.line.agi  !=  data.income.agi ||
     tax.federal.line.netTax+(advised:Int)  !=  prior.federal.line.netTax then none
  return ⟨advised,tax.federal.line.agi,tax.federal.line.netTax,tax.california.netTax,tax.netTax⟩

def rothRule (key : String) (x : TwoRoths) : Option (Resolution AfterCredit) :=
  if key=="US:25B" then (twoSavers x).map fun r => .onlyWhen true r r else none

def rothSpouses (jointIn2023 : Bool) : TwoRoths :=
   ⟨⟨23000,23000⟩,1001,1001,(transitionDistribution jointIn2023).distributions,true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 14000000 in
theorem same_roth_different_distribution_status :
    twoSavers (rothSpouses true)=some ⟨601,46000,852,164,1016⟩ ∧
    twoSavers (rothSpouses false)=some ⟨801,46000,652,164,816⟩ := by decide +kernel

theorem roth_exact (k : String) (x : TwoRoths) (v : AfterCredit) :
    resolve (rothRule k) x=some v ↔ permits (rothRule k) x v :=
  prescribed_effect (rothRule k) x v
end TaxLaw.HouseholdCreditsLaw
