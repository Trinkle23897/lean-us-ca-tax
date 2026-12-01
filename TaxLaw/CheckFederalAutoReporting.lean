import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalCarCollectors
import TaxLaw.CheckFederalCarFurnishing

namespace TaxLaw.CheckFederalAutoReporting
open Lean StatutoryCheck

open CheckFederalCarBalance CheckFederalCarCollectors CheckFederalCarFurnishing

-- Program domain is one calendar 2025 SPVL for one potential
-- recipient. A refinance is its own loan. No aggregation across cars.
structure Facts where
  loan : Loan
  recordBorrowerNamedOrDesignated : Bool
  periods : List Period
  electToFileAndFurnishBelow600 : Bool
  performance : Performance
  deriving Repr, ToJson, FromJson

def data := "§6050AA 核对本笔车贷起算日、总本金、利息收取及应计区间"
def designated := "指定账簿中的主借款人后按其身份核算本笔车贷"
def malformed (x : Facts) :=
  !(x.loan.valid 20251231) ||
    x.periods.any fun q => inScope q && q.receipts.any fun i => !(i.valid x.loan.started)

def interest (x : Facts) := (x.periods.map (total x.loan)).sum

noncomputable def aggregate (x : Facts) := (x.periods.map (reported x.loan)).sum

theorem annual_interest (x : Facts) : interest x = aggregate x := by
  simp only [interest,aggregate,funext (per_receipt x.loan)]

def noRecipient (x : Facts) :=
  x.loan.started.year > 2025 || x.loan.origin.date.year < 2025 ||
    !(x.periods.any fun p => p.receivingInOrdinaryBusinessOrHoldingBusinessLoan &&
        reporter p.collector && jurisdiction p.whereReceived && !p.receipts.isEmpty)

def run (x : Facts) : Outcome Determination :=
  if noRecipient x then .outside
  else if !x.recordBorrowerNamedOrDesignated then .needs designated
  else if malformed x then .needs data
  else if 60000 ≤ interest x then .ordinary (status x.performance (interest x))
  else if 0 < interest x && x.electToFileAndFurnishBelow600 then
    .special (status x.performance (interest x))
  else .outside

def result (x : Facts) (a : Rat) (y : Outcome Determination) : Prop :=
  (y = .outside ∧ (a ≤ 0 ∨ (a < 60000 ∧ x.electToFileAndFurnishBelow600 = false))) ∨
    ∃ d, compliance x.performance a d ∧
      ((60000 ≤ a ∧ y = .ordinary d) ∨
        (0 < a ∧ a < 60000 ∧ x.electToFileAndFurnishBelow600 ∧ y = .special d))

def law (x : Facts) (y : Outcome Determination) : Prop :=
  (noRecipient x ∧ y = .outside) ∨
  (noRecipient x = false ∧
    ((x.recordBorrowerNamedOrDesignated = false ∧ y = .needs designated) ∨
    (x.recordBorrowerNamedOrDesignated ∧
      ((malformed x ∧ y = .needs data) ∨
        (malformed x = false ∧ result x (aggregate x) y)))))

theorem agrees (x : Facts) (y : Outcome Determination) :
    run x = y ↔ law x y := by
  simp only [run,law,result,← effect_of_performance,annual_interest]
  grind

def sample : Facts := ⟨current,true,[domestic],false,delivered⟩

def half : Period :=
  {domestic with receipts := [{january with interestCents := 36000, accruedByEndOf2025Cents := 18000}]}

theorem two_periods_of_one_loan :
    run sample = .ordinary ⟨true,⟨60000,1⟩,20260202,20260331,
        .satisfiedNotice202557,.satisfiedNotice202557⟩ ∧
    run {sample with periods := [half,half]} = run sample ∧
    run {sample with periods := [half]} = .outside ∧
    run {sample with periods := [half], electToFileAndFurnishBelow600 := true} =
      .special ⟨false,⟨30000,1⟩,20260202,20260331,.outstandingWaiver6724a,
        .outstandingConsiderPenalty⟩ := by decide +kernel

theorem no_business_or_borrower_unknown :
    run {sample with recordBorrowerNamedOrDesignated := false} = .needs designated ∧
    run {sample with
      recordBorrowerNamedOrDesignated := false
      periods := [{domestic with receivingInOrdinaryBusinessOrHoldingBusinessLoan := false}]} =
      .outside := by decide +kernel

def filing : Rule := rule law run agrees sample
-- Only the allocable portion of a mixed loan is the SPVL under
-- Treas. Reg. §§1.163-16(d)(2)(iii)(A), 1.6050AA-1(b)(7).
theorem notice_identifies_the_specified_loan :
    interest sample = 60000 ∧
    run {sample with performance := {delivered with
      noticeTotal := some ⟨⟨2026,2,2⟩,true,72000,1⟩}} =
      .ordinary ⟨true,⟨60000,1⟩,20260202,20260331,.outstandingWaiver6724a,
        .outstandingConsiderPenalty⟩ := by decide +kernel

end TaxLaw.CheckFederalAutoReporting
