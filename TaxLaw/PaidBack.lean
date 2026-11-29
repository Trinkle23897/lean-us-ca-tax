import TaxLaw.RestorationOrder
namespace TaxLaw.Assess
open Lean
open TaxCode.Individual (Filing)
-- Cash-basis personal compensation. Make distinct entries for any
-- portion not previously included in the same jurisdiction.
structure RestoredPay where
  cents : Nat
  includedUS : Bool
  includedCA : Bool
  deriving ToJson,FromJson,Repr
def taxedBy (s : Bool) (p : RestoredPay) := if s then p.includedCA else p.includedUS
def specifiedPay (s : Bool) (ps : List RestoredPay) :=
  ((ps.filter (taxedBy s)).map RestoredPay.cents)
def paidBasis (s : Bool) (ps : List RestoredPay) : RestorationBasis :=
   ⟨(specifiedPay s ps).sum > 0,true,true,specifiedPay s ps,.no,false,.none⟩
theorem ordinary_rule (s : Bool) (ps : List RestoredPay) :
    RestoreCovered s (paidBasis s ps) ↔ 300000 < (specifiedPay s ps).sum := by
  simp [RestoreCovered,paidBasis];omega
theorem ca_exclusion (p : RestoredPay) (ps : List RestoredPay) (no : ¬p.includedCA) :
    specifiedPay true (p::ps) = specifiedPay true ps := by simp [specifiedPay,taxedBy,no]
structure Unchanged24 where
  filing : Filing
  beforeTaxableDollars : Nat
  fixedNonrefundableBeforeFloor : Nat
  deriving ToJson,FromJson,Repr
inductive OrdinaryPrior where
  | bothSingleResidentSalaryStandard (gross : Nat)
  | computedBasesNoOtherChanges (federal state : Unchanged24)
  deriving Repr,ToJson,FromJson
def priorFacts (s : Bool) : OrdinaryPrior → Unchanged24
  | .bothSingleResidentSalaryStandard wages =>
     if s then ⟨.single,wages-5540,149⟩ else ⟨.single,wages-14600,0⟩
  | .computedBasesNoOtherChanges u c => if s then c else u
def afterExclusion (x : Unchanged24) (cents : Nat) :=
  (x.beforeTaxableDollars*100-cents+50)/100
def liability24 (s : Bool) (x : Unchanged24) (cents : Nat) :=
    ordinary24 s x.filing (afterExclusion x cents) - x.fixedNonrefundableBeforeFloor
theorem before_exclusion (t : Unchanged24) : afterExclusion t 0 = t.beforeTaxableDollars := by
  unfold afterExclusion;omega
theorem when_no_prior_item (p : Unchanged24) (xs : List RestoredPay)
    (noneTaxed : ∀ a ∈ xs, ¬a.includedCA) :
    liability24 true p (specifiedPay true xs).sum = liability24 true p 0 ∧
    originalRight true (paidBasis true xs) = .noPriorInclusion := by
  have empty : xs.filter (taxedBy true) = [] := by
    simpa [List.filter_eq_nil_iff,taxedBy] using noneTaxed
  simp [specifiedPay,empty,paidBasis,originalRight]
structure PaidBack where
  household : Personal.Input
  previousYear : OrdinaryPrior
  repaid : List RestoredPay
  oneClassCashCompensationApparentRightDisprovedDeductibleIn2025 : Bool
  regular24NoOtherChangesAllOtherAmountsWholeDollars : Bool
  noOtherRecoveriesLossesOrOverlappingDeductions : Bool
  deriving ToJson,FromJson,Repr
def amountPaid (q : PaidBack) (s : Bool) := (specifiedPay s q.repaid).sum
def validPrior (q : PaidBack) : Bool :=
 match q.previousYear with
 | .bothSingleResidentSalaryStandard wage =>
    q.repaid.all (fun a => a.includedUS && a.includedCA) &&
    wage ≤ 200000 && amountPaid q false + 3500000 ≤ wage*100
 | .computedBasesNoOtherChanges _ s => s.beforeTaxableDollars ≤ 1000000
def supportedPay (q : PaidBack) :=
  !q.repaid.isEmpty && validPrior q && q.oneClassCashCompensationApparentRightDisprovedDeductibleIn2025 &&
  q.regular24NoOtherChangesAllOtherAmountsWholeDollars && q.noOtherRecoveriesLossesOrOverlappingDeductions &&
  q.household.base.federalItemize.isNone && q.household.base.californiaItemize.isNone &&
  q.household.base.household.filing != .mfs && q.household.base.california.residence.source?.isNone
end TaxLaw.Assess
