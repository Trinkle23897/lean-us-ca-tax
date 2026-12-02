import California.Year
import TaxLaw.IndependentWorkplace

namespace TaxLaw.WorkplaceReports
open Lean StatutoryCheck CheckWorkplace

/-- §1.110-1(c)(3)(i)(F) and (ii)(F) can require different amounts.
    The fact that the lessee has nothing to exclude does not establish
    what the lessor knows. The (b)(5) presumption concerns ownership. -/
structure Lease where
  entered : California.Date
  allowanceFacts : Retail
  deriving Repr, ToJson, FromJson

structure Statements where
  treatment : Treatment
  lesseeAttachmentCents : Option Nat
  lessorAttachmentCents : Outcome Nat
  deriving Repr, DecidableEq, ToJson

def verifyDate := "Check the lease date and applicability of T.D. 8901 to the 2025 payment."
def verifyLessor := "Resolve the lessor's statement when actual use is zero and no written notice was given."

def statements (t : Treatment) : Statements :=
  if t.qualifiedAmountToReport then
    ⟨t, some t.excludedCents, .ordinary t.lessorNonresidentialCents⟩
  else
    ⟨t, none, if t.lessorNonresidentialCents > 0 then .needs verifyLessor else .outside⟩

def report (x : Lease) (result : Outcome Treatment) : Outcome Statements :=
  if !x.entered.valid || x.entered.year > 2025 then .needs verifyDate
  else if x.entered.stamp ≤ 19970805 then .outside
  else if x.entered.stamp < 20001005 then .needs verifyDate
  else match result with
    | .ordinary t => .ordinary (statements t)
    | .needs s => .needs s
    | .outside => .outside
    | .special t => .special (statements t)

def statementsRun (x : Lease) := report x (construction.run x.allowanceFacts)
def statementsLaw (x : Lease) (y : Outcome Statements) :=
  y = report x (IndependentWorkplace.predictLease x.allowanceFacts)

theorem attachments_agree (x : Lease) (y : Outcome Statements) :
    statementsRun x = y ↔ statementsLaw x y := by
  unfold statementsRun statementsLaw
  rw [IndependentWorkplace.lease_result]
  exact eq_comm

def noUse : Retail :=
  {retailer with
    spentDuringYearCents := 0, spentWithinEightAndHalfMonthsCents := 0,
    reimbursedUndepreciatedPriorCostsCents := 0}
def emptyProject : Lease := ⟨⟨2025,1,1⟩,noUse⟩
def attachments := rule statementsLaw statementsRun attachments_agree emptyProject

theorem lessor_has_separate_facts :
    statementsRun emptyProject =
      .ordinary ⟨⟨0,1000000,1000000,false⟩,none,.needs verifyLessor⟩ ∧
    statementsRun {emptyProject with allowanceFacts := {noUse with writtenNoticeOfActualUse := true}} =
      .ordinary ⟨⟨0,1000000,0,false⟩,none,.outside⟩ ∧
    statementsRun {emptyProject with allowanceFacts := retailer} =
      .ordinary ⟨⟨700000,300000,1000000,true⟩,some 700000,.ordinary 1000000⟩ ∧
    statementsRun {emptyProject with entered := ⟨2000,10,4⟩} = .needs verifyDate ∧
    statementsRun {emptyProject with entered := ⟨1997,8,5⟩} = .outside := by decide +kernel

/-- §119(b)(3). Keep the original premises test for the value of the meal.
    An offsite fixed-charge claim needs a separate basis for relief. -/
def checkCharge := "Verify authority for a mandatory offsite meal charge under section 119(b)(3)."

def charges (x : Meals) : Outcome Exclusion :=
  if !x.onPremises && x.toWhom == .employee && x.furnishedInKindByEmployer &&
      !x.mayElectCashInstead && x.independentBusinessReason && x.chargeMandatoryEvenIfDeclined &&
      x.periodicChargePaidCents > 0 then .needs checkCharge
  else furnished.run (.meal x)

def chargeLaw (x : Meals) (y : Outcome Exclusion) : Prop :=
  if x.onPremises = false ∧ x.toWhom = .employee ∧ x.furnishedInKindByEmployer = true ∧
      x.mayElectCashInstead = false ∧ x.independentBusinessReason = true ∧
      x.chargeMandatoryEvenIfDeclined = true ∧ x.periodicChargePaidCents ≠ 0
    then y = .needs checkCharge else y = IndependentWorkplace.cafeteria x

theorem charges_agree (x : Meals) (y : Outcome Exclusion) :
    charges x = y ↔ chargeLaw x y := by
  simp only [charges, IndependentWorkplace.benefit_result, IndependentWorkplace.predictBenefit,
    chargeLaw, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq, Nat.pos_iff_ne_zero,
    and_assoc]
  split <;> exact eq_comm

def offsite : Meals := {canteen with onPremises := false, independentBusinessReason := true}
def fixedCharges := rule chargeLaw charges charges_agree offsite

theorem periodic_meals :
    charges offsite = .needs checkCharge ∧
    charges {offsite with onPremises := true} = .ordinary (.meal 700 225) ∧
    charges {offsite with periodicChargePaidCents := 0} = .outside ∧
    charges {offsite with chargeMandatoryEvenIfDeclined := false} = .outside ∧
    charges {offsite with toWhom := .spouse} = .outside := by decide +kernel

end TaxLaw.WorkplaceReports
