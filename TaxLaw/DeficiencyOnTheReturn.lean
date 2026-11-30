import TaxLaw.ReadingEveryParagraph
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
-- Amounts in cents. Net ordinary credits before entering the tax field.
-- IRC 6211(b)(1) payments stay separate from the signed tax base.
inductive RefundableItem where
  | dependentCare21g | child24dOrI1 | education25Ai | earned32 | fuel34
  | health35 | firstHome36 | premium36B | relief6428 | second6428A | third6428B | advanced7527A
  deriving Repr,ToJson,FromJson

structure ImposedAndRefundable where
  taxBeforeRefundablesCents : Nat
  refundableCredits : List (RefundableItem × Nat)
  estimated31and33orTerminationPayments : Nat
  deriving Repr,ToJson,FromJson

def creditSum6211 (p : ImposedAndRefundable) := (p.refundableCredits.map Prod.snd).sum
def signedTaxBeforePayments (p : ImposedAndRefundable) : Int :=
   Int.ofNat p.taxBeforeRefundablesCents - Int.ofNat (creditSum6211 p)
def deficiencyDelta (imposed shown : Int) (earlier assessedRebates : Nat) :=
   (imposed - (shown + Int.ofNat earlier - Int.ofNat assessedRebates)).toNat

theorem independent_of_estimated_tax (p : ImposedAndRefundable) (n : Nat) :
  signedTaxBeforePayments {p with estimated31and33orTerminationPayments:=n} =
   signedTaxBeforePayments p := rfl

-- Ground for each refund, credit or abatement: liability previously
-- overcomputed, as distinguished from an unrelated repayment.
abbrev Repayments := List (Bool × Nat)
def rebates6211 (r : Repayments) := ((r.filter Prod.fst).map Prod.snd).sum
def netShown (tax : Option ImposedAndRefundable) :=
   (tax.map signedTaxBeforePayments).getD 0

inductive DeficiencyKind where
  | income | estateOrGift | excise (chapter : Nat) | outside
  deriving Repr,ToJson,FromJson,DecidableEq

def within6211 : DeficiencyKind → Bool
 | .outside => false
 | .excise n => 41≤n && n≤44
 | _ => true

structure DeficiencyEvidence where
  levy : DeficiencyKind
  imposed : ImposedAndRefundable
  shown : Option ImposedAndRefundable
  computed6014 : Option ImposedAndRefundable
  priorDeficienciesCents : Nat
  repayments : Repayments
  partnershipAdjustedOutsideSubchapterC : Bool
  deriving Repr,ToJson,FromJson

def return6211 (q : DeficiencyEvidence) :=
   if q.levy == .income then q.computed6014.orElse (fun _ => q.shown) else q.shown

def usableDeficiency (q : DeficiencyEvidence) :=
   within6211 q.levy && !q.partnershipAdjustedOutsideSubchapterC &&
    (q.levy == .income || (creditSum6211 q.imposed == 0 && q.shown.all (fun s => creditSum6211 s == 0)))
def amount6211 (q : DeficiencyEvidence) : Option Nat :=
  if usableDeficiency q then
    some (deficiencyDelta (signedTaxBeforePayments q.imposed) (netShown (return6211 q))
      q.priorDeficienciesCents (rebates6211 q.repayments))
  else none

inductive ComputationEffect where
  | cents (value : Int)
  | fractionCents (numerator denominator : Nat)
  | basisPoints (rate : Nat)
  | found (fact : Bool)
  | duty (action : String)
  | refer (rule : String)
  | noPenalty
  | needProperInputs
  deriving Repr,DecidableEq,ToJson

inductive DeficiencyQuery where
  | deficiencyIRS (q : DeficiencyEvidence)
  deriving Repr,ToJson,FromJson

def deficiencyPlan : DeficiencyQuery → Plan ComputationEffect
 | .deficiencyIRS q =>
    let valid := usableDeficiency q
    let shown := netShown (return6211 q)
    let actual := signedTaxBeforePayments q.imposed
    let rebates := rebates6211 q.repayments
    ⟨"US:6211",[
    [clause valid False (.cents ((amount6211 q).getD 0)),
     clause (within6211 q.levy ∧ ¬valid) False .needProperInputs],
    [clause valid False (.cents (shown+Int.ofNat q.priorDeficienciesCents))],
    [clause valid False (.cents shown)],
    [clause valid False (.cents q.priorDeficienciesCents)],
    [clause valid False (.cents rebates)],
    [clause True False (.found (within6211 q.levy))],
    [clause (valid ∧ q.levy= .income) False (.duty "Ignore estimated tax, withholding, section 33 and termination assessment credits on both sides.")],
    [clause valid False (.cents rebates)],
    [clause (valid ∧ q.levy= .income ∧ q.computed6014.isSome) False (.cents shown)],
    [clause (valid ∧ q.levy= .income) False (.duty "Include excess designated refundable credits in the calculation.")],
    [clause (valid ∧ actual<0) False (.cents actual)],
    [clause (valid ∧ shown<0) False (.cents shown)],
    [clause (valid ∧ (actual<0 ∨ shown<0)) False (.duty "Carry negative tax through the comparison.")],
    [clause q.partnershipAdjustedOutsideSubchapterC False (.refer "Chapter 63 subchapter C controls partnership adjustments.")]]⟩

def excessRefund6211 : DeficiencyEvidence :=
  ⟨.income,⟨10000,[(.earned32,30000)],0⟩,some ⟨10000,[(.earned32,90000)],4000⟩,
     none,12000,[(true,5000),(false,4000)],false⟩

theorem credit_only_deficiency : amount6211 excessRefund6211=some 53000 := by decide +kernel


abbrev DeficiencyQueryOutcome := Judgments ComputationEffect
abbrev deficiencyRebateRule := readPlan deficiencyPlan

theorem deficiencyRebate_cases (k : String) (x : DeficiencyQuery) (v : DeficiencyQueryOutcome) :
    resolve (deficiencyRebateRule k) x=some v ↔ permits (deficiencyRebateRule k) x v :=
  prescribed_effect (deficiencyRebateRule k) x v
end TaxLaw.HouseholdCreditsLaw
