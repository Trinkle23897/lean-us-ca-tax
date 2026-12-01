import TaxLaw.StatutoryCheck

namespace TaxLaw.CheckSecretary
open Lean StatutoryCheck

inductive Code
  | general2204 | llc1771309 | public6810 | mutual8810
  deriving Repr, ToJson, FromJson, DecidableEq

inductive Reorganization
  | noChange | dissolvedOrCanceled | mergedIntoAnother | convertedToDomestic | convertedToForeign
  deriving Repr, ToJson, FromJson, DecidableEq

/-- Facts for one 2025 filing period. The findings are the Secretary of
    State's, distinct from the entity's allegations. -/
structure Facts where
  authority : Code
  certified : Bool
  assessed : Bool
  changeByCertification : Reorganization
  specifiedSuspensionOnLastDay : Bool
  statementFoundTimely : Bool
  feeFoundTimely : Bool
  noticeOmittedBySecretaryError : Bool
  waiverGranted : Bool
  otherPurportedDecertification : Bool
  stillMissingPeriodStatement : Bool
  noStatementInPreceding24Months : Bool
  deriving Repr, ToJson, FromJson

inductive Order
  | excluded
  | preventCertification
  | promptlyDecertify (abateDollars : Nat) (printedReferenceIn19141 : Bool)
  | suspensionProcedure (reconcileExistingAssessment : Bool)
  | impose (dollars : Nat)
  | finalDueAndCollectAsTax (dollars interest : Nat)
  deriving Repr, ToJson, DecidableEq

def dollars (s : Code) : Nat :=
  if s == .general2204 || s == .llc1771309 then 250 else 50

def exemption (x : Facts) : Bool :=
  x.specifiedSuspensionOnLastDay || (x.changeByCertification != .noChange &&
    !(x.authority == .llc1771309 && x.changeByCertification == .convertedToDomestic))

def correct (x : Facts) : Bool :=
  x.statementFoundTimely || (x.authority == .llc1771309 && x.feeFoundTimely) ||
    ((x.authority == .general2204 || x.authority == .llc1771309) && x.noticeOmittedBySecretaryError)

def printed (x : Facts) : Bool :=
  x.authority == .general2204 || (correct x && x.authority != .llc1771309)

/-- §17713.09(e) commands decertification and abatement directly.
    Its (f) and the other codes' (f) separately allow a waiver. -/
def decidePenalty (x : Facts) : Outcome Order :=
  if exemption x then .special .excluded
  else if !x.certified then
    if x.assessed then .needs "Verify the assessment and original certification"
    else if x.waiverGranted then .special .preventCertification else .outside
  else if correct x || x.waiverGranted then
    .special (.promptlyDecertify (if x.assessed then dollars x.authority else 0) (printed x))
  else if x.noticeOmittedBySecretaryError then .needs "Verify notice and authority to certify"
  else if x.otherPurportedDecertification then .needs "Verify the Secretary's authority to decertify"
  else if x.authority == .llc1771309 && x.changeByCertification == .convertedToDomestic then
    .needs "Was a conversion filing effective as a certificate of cancellation?"
  else if x.stillMissingPeriodStatement && x.noStatementInPreceding24Months then
    .special (.suspensionProcedure x.assessed)
  else if x.assessed then .ordinary (.finalDueAndCollectAsTax (dollars x.authority) 0)
  else .ordinary (.impose (dollars x.authority))

def amount : Code → Nat
  | .llc1771309 | .general2204 => 250
  | .public6810 | .mutual8810 => 50

abbrev excluded (x : Facts) : Prop :=
  x.specifiedSuspensionOnLastDay ∨ x.changeByCertification = .dissolvedOrCanceled ∨
  x.changeByCertification = .mergedIntoAnother ∨ x.changeByCertification = .convertedToForeign ∨
  (x.authority ≠ .llc1771309 ∧ x.changeByCertification = .convertedToDomestic)

abbrev mandatory (x : Facts) : Prop :=
  x.statementFoundTimely ∨
  (x.authority = .llc1771309 ∧ (x.noticeOmittedBySecretaryError ∨ x.feeFoundTimely)) ∨
  (x.authority = .general2204 ∧ x.noticeOmittedBySecretaryError)

def inList (x : Facts) : Bool :=
  match x.authority with
  | .general2204 => true
  | .llc1771309 => false
  | .public6810 | .mutual8810 => x.statementFoundTimely

def reading (x : Facts) (y : Outcome Order) : Prop :=
  (excluded x ∧ y = .special .excluded) ∨
  (¬excluded x ∧
    if x.certified then
      if x.waiverGranted ∨ mandatory x then
        y = .special (.promptlyDecertify (if x.assessed then amount x.authority else 0) (inList x))
      else if x.noticeOmittedBySecretaryError then y = .needs "Verify notice and authority to certify"
      else if x.otherPurportedDecertification then y = .needs "Verify the Secretary's authority to decertify"
      else if x.changeByCertification = .convertedToDomestic ∧ x.authority = .llc1771309 then
        y = .needs "Was a conversion filing effective as a certificate of cancellation?"
      else if x.noStatementInPreceding24Months ∧ x.stillMissingPeriodStatement then
        y = .special (.suspensionProcedure x.assessed)
      else if x.assessed then y = .ordinary (.finalDueAndCollectAsTax (amount x.authority) 0)
      else y = .ordinary (.impose (amount x.authority))
    else if x.assessed then y = .needs "Verify the assessment and original certification"
    else if x.waiverGranted then y = .special .preventCertification
    else y = .outside)

theorem agrees (x : Facts) (y : Outcome Order) : decidePenalty x = y ↔ reading x y := by
  have a : amount x.authority = dollars x.authority := by cases x.authority <;> rfl
  have b : exemption x = true ↔ excluded x := by
    cases h : x.changeByCertification <;> simp [exemption,excluded,h]
  have c : correct x = true ↔ mandatory x := by simp [correct,mandatory]; grind
  have d : printed x = inList x := by
    cases h : x.authority <;> cases s : x.statementFoundTimely <;> simp [printed,inList,correct,h,s]
  simp [decidePenalty,reading,d,← b,← c,a]
  grind

def paidBeforeDeadline : Facts :=
  ⟨.llc1771309,true,true,.noChange,false,false,true,false,false,false,false,false⟩

theorem fee_relief :
    decidePenalty paidBeforeDeadline = .special (.promptlyDecertify 250 false) ∧
    decidePenalty { paidBeforeDeadline with authority := .general2204 } =
      .ordinary (.finalDueAndCollectAsTax 250 0) ∧
    decidePenalty { paidBeforeDeadline with authority := .public6810 } =
      .ordinary (.finalDueAndCollectAsTax 50 0) ∧
    decidePenalty { paidBeforeDeadline with feeFoundTimely := false, changeByCertification := .convertedToDomestic } =
      .needs "Was a conversion filing effective as a certificate of cancellation?" ∧
    decidePenalty { paidBeforeDeadline with changeByCertification := .dissolvedOrCanceled } = .special .excluded ∧
    decidePenalty { paidBeforeDeadline with authority := .mutual8810, noticeOmittedBySecretaryError := true } =
      .needs "Verify notice and authority to certify" ∧
    decidePenalty { paidBeforeDeadline with feeFoundTimely := false, otherPurportedDecertification := true } =
      .needs "Verify the Secretary's authority to decertify" := by decide +kernel

/-- Corp. Code §§2205, 5008.6 and 17713.10. Actual suspension
    requires its own notice and cure period. -/
theorem continuous_omission (category : Code) :
    decidePenalty { paidBeforeDeadline with
      authority := category
      feeFoundTimely := false
      stillMissingPeriodStatement := true
      noStatementInPreceding24Months := true } = .special (.suspensionProcedure true) := by
  cases category <;> decide +kernel

def statement := rule reading decidePenalty agrees paidBeforeDeadline

end TaxLaw.CheckSecretary
