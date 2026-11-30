import TaxLaw.SupplementCollection
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.RealEstateLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)
open Supp (Enrollment Additions Limits)

-- A cancellation test takes the sum due on ONE bill (including both
-- installments). A small amount on a roll alone gives no authority.
structure SmallBill where
  taxCents : Nat
  doesNotJustifyCollectionCost : Bool
  collectorRecommends : Bool
  costToAssessAndCollectCents : Nat
  ordinanceForBills : Bool
  ordinanceForAssessment : Bool
  auditorCancelsUnder4986_8 : Bool
  consequentialNonpaymentCharges : Nat
  improvementBondsOfThese : Nat
  deriving Repr, ToJson, FromJson

def recommended (x : SmallBill) :=
  x.doesNotJustifyCollectionCost && x.collectorRecommends

def smallSupplement (x : SmallBill) := x.taxCents ≤ 2000 && recommended x

inductive BillingTest where
  | assessment (x : Enrollment)
  | cancellation (supplemental : Bool) (x : SmallBill)
  deriving Repr, ToJson, FromJson

inductive BillingResult where
  | roll (entry : Additions)
  | noValidity (outOfScope late : Bool)
  | twoEqualInstallments (eachHalfCents : Nat)
  | computeRefund (maximumCents : Nat)
  | mayCancelBill (permitted : Bool) (additionalChargesCancelable : Nat)
  | ordinanceOnlyNoNewAnnualExemption (authority : Option String)
  deriving Repr, ToJson, DecidableEq

def billRule (k : String) : BillingTest → Option (Resolution BillingResult)
  | .assessment x => do
    let r ← (Supp.enroll x).toOption
    let valid := r.inTime && r.authorized
    let reject := BillingResult.noValidity (!r.authorized) (!r.inTime)
    if k == "75.11" then return .onlyWhen valid reject (.roll r)
    guard (k == "75.41")
    -- Display the installments/refund only for a single assessment.
    guard (!(r.current.isSome && r.next.isSome))
    let total := r.netTaxChangeCents
    return ⟨valid,total < 0,reject,.twoEqualInstallments total.toNat,
                                   .computeRefund total.natAbs⟩
  | .cancellation supplement x => do
    guard (x.taxCents > 0 && x.improvementBondsOfThese ≤ x.consequentialNonpaymentCharges)
    if k == "75.55" && supplement then
      let choice := Supp.lowCost x.ordinanceForBills x.ordinanceForAssessment
                          x.taxCents x.costToAssessAndCollectCents
      return .onlyWhen choice.isSome (.ordinanceOnlyNoNewAnnualExemption none)
                                     (.ordinanceOnlyNoNewAnnualExemption choice)
    guard (k == "4986.8" || (k == "75.41" && supplement))
    let permit := if supplement then smallSupplement x else recommended x
    let extra := x.consequentialNonpaymentCharges-x.improvementBondsOfThese
    return ⟨permit,x.auditorCancelsUnder4986_8,.mayCancelBill false 0,
                                         .mayCancelBill true 0,.mayCancelBill true extra⟩

theorem cancellation_grounds (x : SmallBill) :
    smallSupplement x ↔ x.taxCents ≤ 2000 ∧ x.doesNotJustifyCollectionCost ∧ x.collectorRecommends := by
  simp [smallSupplement,recommended]

theorem ordinance_assessor (b a : Bool) (tax cost : Nat) :
    Supp.lowCost b a tax cost = some "assessor cancellation" ↔
      tax ≤ 5000 ∧ tax < cost ∧ b=false ∧ a=true := by
  cases b <;> cases a <;> by_cases h : tax ≤ 5000 ∧ tax < cost <;> simp [Supp.lowCost,h]

theorem cumulative_and_current (c : Supp.Cause) (r : Supp.OnRoll) :
    Supp.netChange c r + r.priorNetEntries = Supp.mostRecent c r - r.whole := by
  have h := Supp.no_reassessment_twice r c
  omega

def debtCancellation (cents : Nat) (recommend : Bool) : BillingTest :=
  .cancellation true ⟨cents,true,recommend,5001,false,true,true,8500,7300⟩

def lateUnrecorded (lateReport : Bool) : BillingTest :=
  .assessment {Supp.house true with
    entered := ⟨2033,7,1⟩,
    limit := ⟨false,false,lateReport,false,[]⟩}

def cheaperHouse : Enrollment :=
  {Supp.house true with cause := .entire 450000}

theorem rate_refund_and_discretion :
    resolve (billRule "75.41") (.assessment cheaperHouse) = some (.computeRefund 60000) ∧
    resolve (billRule "4986.8") (debtCancellation 2000 true) = some (.mayCancelBill true 1200) ∧
    resolve (billRule "75.41") (debtCancellation 2000 false) = some (.mayCancelBill false 0) ∧
    resolve (billRule "75.41") (debtCancellation 2001 true) = some (.mayCancelBill false 0) ∧
    resolve (billRule "75.11") (lateUnrecorded false) = some (.noValidity false true) := by
  decide +kernel

theorem supplement_billed (k : String) (x : BillingTest) (v : BillingResult) :
    resolve (billRule k) x=some v ↔ permits (billRule k) x v :=
  prescribed_effect (billRule k) x v
end TaxLaw.RealEstateLaw
