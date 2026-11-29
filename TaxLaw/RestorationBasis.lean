import TaxLaw.PriorMatching
namespace TaxLaw.Assess
open Lean
-- Determine the $3,000 threshold on deductions of the same class
-- before whole-dollar return rounding. An otherwise allowable
-- deduction and the absence of an overriding regulation are facts.
inductive InventorySale where
  | no | stockInTrade | inventoryIfOnHand | heldForCustomers
  deriving DecidableEq,Repr,ToJson,FromJson
inductive RateCause where
  | none | authorizedPublicBody | courtOrder | settlement | threatenedOrImminentLitigation
  deriving DecidableEq,Repr,ToJson,FromJson
structure RestorationBasis where
  includedUnderApparentUnrestrictedRight : Bool
  allowableBecauseNoRightEstablishedAfterClose : Bool
  individualRepaymentDeductibleHereThisYear : Bool
  amountsSameClassCents : List Nat
  includedBecauseOfDisposition : InventorySale
  utility7701a33WithoutLastTwoSentences : Bool
  repaymentWithRespectToRates : RateCause
  deriving Repr,ToJson,FromJson
def companyRates (x : RestorationBasis) :=
  x.utility7701a33WithoutLastTwoSentences && x.repaymentWithRespectToRates != .none
inductive Barrier where
 | noPriorInclusion | deductionBasis | atMost3000 | inventory | eligible
 deriving DecidableEq,Repr,ToJson
def originalRight (s : Bool) (x : RestorationBasis) : Barrier :=
  if !x.includedUnderApparentUnrestrictedRight then .noPriorInclusion
  else if !(if s then x.individualRepaymentDeductibleHereThisYear
                      else x.allowableBecauseNoRightEstablishedAfterClose) then .deductionBasis
  else if x.amountsSameClassCents.sum ≤ 300000 then .atMost3000
  else if x.includedBecauseOfDisposition != .no && (s || !companyRates x) then .inventory
  else .eligible
def RestoreCovered (s : Bool) (x : RestorationBasis) :=
  x.includedUnderApparentUnrestrictedRight ∧ x.amountsSameClassCents.sum > 300000 ∧
  (s → x.individualRepaymentDeductibleHereThisYear) ∧
  (¬s → x.allowableBecauseNoRightEstablishedAfterClose) ∧
  (x.includedBecauseOfDisposition ≠ .no →
    ¬s ∧ x.utility7701a33WithoutLastTwoSentences ∧ x.repaymentWithRespectToRates ≠ .none)
theorem may_restore (s : Bool) (x : RestorationBasis) :
   originalRight s x = .eligible ↔ RestoreCovered s x := by
  cases s <;> simp [originalRight,RestoreCovered,companyRates] <;> grind
theorem utility_exception_federal (x : RestorationBasis) (p : x.includedBecauseOfDisposition ≠ .no) :
    originalRight true x ≠ .eligible ∧
    (originalRight false x = .eligible → companyRates x) := by
  simp [may_restore,RestoreCovered,companyRates,p]
theorem no_rounding_before_threshold (s : Bool) (x : RestorationBasis) (apparent : x.includedUnderApparentUnrestrictedRight)
    (fed : x.allowableBecauseNoRightEstablishedAfterClose) (ca : x.individualRepaymentDeductibleHereThisYear)
    (others : x.includedBecauseOfDisposition = .no) :
    originalRight s {x with amountsSameClassCents:=[200000,100000]} = .atMost3000 ∧
    originalRight s {x with amountsSameClassCents:=[200000,100001]} = .eligible := by
  cases s <;> simp [originalRight,apparent,fed,ca,others]
end TaxLaw.Assess
