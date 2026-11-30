import TaxLaw.ReadingEveryParagraph
import TaxLaw.SizeOfIncomeUnderstatement
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
structure Comparison where
  reported : Nat
  correct : Nat
  deriving Repr,ToJson,FromJson

def tooHigh (percent : Nat) (p : Comparison) :=
  p.reported > p.correct && 100*p.reported≥percent*p.correct
def tooLow (percent : Nat) (p : Comparison) :=
  p.reported < p.correct && 100*p.reported≤percent*p.correct

-- Disjoint portions of the §482 net increase determined without carries.
-- Proof of timely production includes a properly satisfied request.
structure TransferAdjustment where
  amountCents : Nat
  reasonableSpecifiedMethod : Bool
  noAdequateSpecifiedMethodAlternativeClearlyReflects : Bool
  contemporaneousMethodAndReasonablenessDocumentation : Bool
  producedDaysAfterRequest : Option Nat
  requestPendingOrNotMade : Bool
  solelyForeignCorporations : Bool
  affectsUSSourceOrConnectedIncome : Bool
  deriving Repr,ToJson,FromJson

def methodSupplied (p : TransferAdjustment) :=
   p.requestPendingOrNotMade || p.producedDaysAfterRequest.any (·≤30)
def backedMethod (p : TransferAdjustment) :=
   p.contemporaneousMethodAndReasonablenessDocumentation && methodSupplied p
def foreignTransfer (p : TransferAdjustment) :=
   p.solelyForeignCorporations && !p.affectsUSSourceOrConnectedIncome
def except482 (p : TransferAdjustment) :=
   foreignTransfer p || ((p.reasonableSpecifiedMethod || p.noAdequateSpecifiedMethodAlternativeClearlyReflects) && backedMethod p)

structure Misvaluation where
  chapterOneProperty : Option Comparison
  relatedPrice : Option Comparison
  actuarialPension404a1or2 : Option Comparison
  estateGiftValue : Option Comparison
  relevantUnderpaymentCents : Nat
  annualNet482Cents : Nat
  adjustments : List TransferAdjustment
  applicable482Portion : Option TransferAdjustment
  grossReceiptsCents : Nat
  regularTaxUsesDifferentBase : Bool
  deriving Repr,ToJson,FromJson

def ignored482 (v : Misvaluation) :=
  ((v.adjustments.filter except482).map TransferAdjustment.amountCents).sum
def testable482 (v : Misvaluation) := v.annualNet482Cents-ignored482 v
def netViolation (gross : Bool) (v : Misvaluation) :=
   let p := testable482 v
   let ceilingCents := if gross then 2000000000 else 500000000
   (p>ceilingCents || (100*p > (if gross then 20 else 10)*v.grossReceiptsCents))
def propertyTest (gross : Bool) (v : Misvaluation) :=
  v.chapterOneProperty.any (tooHigh (if gross then 200 else 150))
def priceTest (gross : Bool) (v : Misvaluation) :=
  v.relatedPrice.any fun p => tooHigh (if gross then 400 else 200) p || tooLow (if gross then 25 else 50) p

def valuationFloor (kind : ReturnEntity) := if kind== .otherCorporation then 1000000 else 500000
def exceedsFloor (kind : ReturnEntity) (v : Misvaluation) := decide (v.relevantUnderpaymentCents>valuationFloor kind)
def chapterTest (kind : ReturnEntity) (gross : Bool) (v : Misvaluation) :=
  exceedsFloor kind v && (propertyTest gross v || priceTest gross v ||
      (v.applicable482Portion.isSome && netViolation gross v))
def pensionTest (gross : Bool) (v : Misvaluation) :=
  v.relevantUnderpaymentCents>100000 &&
    v.actuarialPension404a1or2.any (tooHigh (if gross then 400 else 200))
def successionTest (gross : Bool) (v : Misvaluation) :=
  v.relevantUnderpaymentCents>500000 &&
    v.estateGiftValue.any (tooLow (if gross then 40 else 65))

-- Aggregate the floor over the relevant category and period including
-- the decedent's whole estate for ch. 11. Compare separate portions
-- using their respective category totals.
def valueViolation (ca gross : Bool) (kind : ReturnEntity) (v : Misvaluation) :=
   chapterTest kind gross v || pensionTest gross v || (!ca && successionTest gross v)

def transferTestSample (day : Nat) : TransferAdjustment :=
   ⟨1000000000,true,false,true,some day,false,false,false⟩
def transferYear (day : Nat) : Misvaluation :=
   ⟨none,none,none,none,3000000,1000000000,[transferTestSample day],some (transferTestSample day),6000000000,false⟩

theorem request_deadline_matters :
  testable482 (transferYear 30)=0 ∧ chapterTest .otherCorporation false (transferYear 31) ∧
    ¬chapterTest .otherCorporation true (transferYear 31) := by decide +kernel

def valuationExample (claimed percentPenaltyBase : Nat) : Misvaluation :=
  ⟨some ⟨claimed,100⟩,none,none,none,percentPenaltyBase,0,[],none,0,false⟩

theorem inclusive_ratio_strict_base :
  ¬chapterTest .individual false (valuationExample 150 500000) ∧
  chapterTest .individual false (valuationExample 150 500001) ∧
  chapterTest .individual true (valuationExample 200 500001) := by decide +kernel
end TaxLaw.HouseholdCreditsLaw
