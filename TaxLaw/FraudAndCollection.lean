import TaxLaw.ReadingEveryParagraph
import TaxLaw.ProofOfReasonableCause
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
-- For each spouse, calculate exposure after the government's proof of at
-- least some fraud. Nonfraud portions are established by preponderance.
structure FraudEvidence where
  tax : Underpayment
  someFraudEstablished : Bool
  joint : Bool
  thisSpouseFraud : Bool
  provenNonfraudCents : Nat
  distinctProtected6664Cents : Nat
  deriving Repr,ToJson,FromJson

def exposedSpouse (e : FraudEvidence) := !e.joint || e.thisSpouseFraud
def presumedFraud (e : FraudEvidence) :=
  if e.someFraudEstablished then underpaid e.tax - e.provenNonfraudCents else 0
def fraudBase (e : FraudEvidence) :=
  if e.tax.taxpayerFiledOtherThan6020b && exposedSpouse e
  then presumedFraud e - e.distinctProtected6664Cents else 0

theorem no_imputation_to_spouse (e : FraudEvidence) (j : e.joint) (h : e.thisSpouseFraud=false) :
   fraudBase e=0 := by simp [fraudBase,exposedSpouse,j,h]

inductive ChapterAddition where
 | filing6651 | estimated6654 | estimated6655 | other68
 deriving Repr,ToJson,FromJson,DecidableEq

structure TreatmentOfAddition where
  kind : ChapterAddition
  yearReturnFiled : Bool
  amountCents : Nat
  from6211DeficiencyCents : Nat
  otherTitleRule : Bool
  deriving Repr,ToJson,FromJson

def eligibleForChapter63B (x : TreatmentOfAddition) : Nat :=
  match x.kind with
  | .filing6651 => min x.amountCents x.from6211DeficiencyCents
  | .estimated6654 | .estimated6655 => if x.yearReturnFiled then 0 else x.amountCents
  | .other68 => x.amountCents

inductive FraudOrProcedure where
 | civilFraud (e : FraudEvidence)
 | collectPenalty (x : TreatmentOfAddition)
 deriving Repr,ToJson,FromJson

def fraudProcedurePlan : FraudOrProcedure → Plan ComputationEffect
 | .civilFraud e =>
    ⟨"US:6663",[
      [clause (e.tax.taxpayerFiledOtherThan6020b ∧ e.someFraudEstablished)
          (¬exposedSpouse e) (.fractionCents (3*fraudBase e) 4)],
      [clause e.someFraudEstablished False (.cents (presumedFraud e))],
      [clause e.joint e.thisSpouseFraud .noPenalty]]⟩
 | .collectPenalty x =>
    let normal := !x.otherTitleRule
    let est := x.kind == .estimated6654 || x.kind == .estimated6655
    ⟨"US:6665",[
      [clause True x.otherTitleRule (.found true)],
      [clause normal False (.duty "Pay upon notice and demand. Use tax assessment and collection procedures.")],
      [clause normal False (.duty "Title references to tax include chapter 68 additions, extra amounts and penalties.")],
      [clause normal False (.cents (eligibleForChapter63B x))],
      [clause (normal ∧ x.kind = .filing6651) False (.cents (eligibleForChapter63B x))],
      [clause (normal ∧ est) x.yearReturnFiled (.cents x.amountCents)]]⟩

-- An inflated withholding entry changes the underpayment under
-- 1.6664-2(c), while the deficiency strips it out on both sides.
def misleadingWithholding : Underpayment :=
  ⟨true,⟨250000,[],100000⟩,⟨250000,[],180000⟩,0,[]⟩
def onlyWithholding : DeficiencyEvidence :=
  ⟨.income,misleadingWithholding.imposed,some misleadingWithholding.shown,none,0,[],false⟩
def spouseReview (involved : Bool) : FraudEvidence :=
  ⟨misleadingWithholding,true,true,involved,20000,0⟩

theorem zero_deficiency_with_underpayment :
  amount6211 onlyWithholding=some 0 ∧ underpaid misleadingWithholding=80000 ∧
     3*fraudBase (spouseReview true)=4*45000 ∧ fraudBase (spouseReview false)=0 := by decide +kernel

theorem deficiency_portion_only (a b : Nat) (h : b≤a) :
    eligibleForChapter63B ⟨.filing6651,true,a,b,false⟩=b := Nat.min_eq_right h


abbrev FraudOrProcedureOutcome := Judgments ComputationEffect
abbrev penaltyCollectionRule := readPlan fraudProcedurePlan

theorem penaltyCollection_cases (k : String) (x : FraudOrProcedure) (v : FraudOrProcedureOutcome) :
    resolve (penaltyCollectionRule k) x=some v ↔ permits (penaltyCollectionRule k) x v :=
  prescribed_effect (penaltyCollectionRule k) x v
end TaxLaw.HouseholdCreditsLaw
