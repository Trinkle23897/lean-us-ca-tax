import TaxLaw.CheckCorporateShortYears
import TaxLaw.StartingYearsAndRates

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

namespace Commencing
open California (Date)

/-- Formation alone is not commencement. Each alternative identifies
    the provision capable of producing the annual adjustment. -/
inductive Stage where
  | changedToFranchiseTax (event : CaliforniaYear)
  | firstFollowingPeriod (formerSourceOnlyStartedCaliforniaBusiness : FirstBusiness)
  | earlierAssessment (start : FirstBusiness) (taxableYearNumber : Nat)
  | seriesOfShortPeriods (period : LaterYear)
  deriving Repr, ToJson, FromJson

def Stage.known : Stage → Bool
  | .changedToFranchiseTax y => taxRecords y
  | .firstFollowingPeriod p | .earlierAssessment p _ => p.firstCommencedCalifornia.valid
  | .seriesOfShortPeriods t => validLengths t

def Stage.reached : Stage → Bool
  | .changedToFranchiseTax y => newlyActive y
  | .firstFollowingPeriod p => p.firstCommencedCalifornia.year ≥ 1972 && p.previouslySubjectToChapter3
  | .earlierAssessment p n => (provision p).isSome && 0 < n && n ≤ 3
  | .seriesOfShortPeriods t => shortSequence t

def AdjustedByChapter : Stage → Prop
  | .changedToFranchiseTax y => TradingAfterSourceOnly y
  | .firstFollowingPeriod p => p.previouslySubjectToChapter3 ∧ 1971 < p.firstCommencedCalifornia.year
  | .earlierAssessment p n => n ∈ [1,2,3] ∧ ∃ k, PreviousStart p k
  | .seriesOfShortPeriods t => Continuing t

theorem adjusted_year (s : Stage) : s.reached ↔ AdjustedByChapter s := by
  cases s with
  | changedToFranchiseTax y => exact new_activity y
  | firstFollowingPeriod p => simp [Stage.reached, AdjustedByChapter]; grind
  | earlierAssessment p n =>
    simp only [Stage.reached, AdjustedByChapter, ←last_eligible_year]
    cases provision p <;> simp
    omega
  | seriesOfShortPeriods t => exact stops_after_first_full t

structure Payment where
  period : Stage
  adjustedLiabilityAfterOtherCredits : Nat
  paymentOnThisAccount : Nat
  incomeFromAnySourceReportedDeferred : Bool
  boardRequiresForPreventionOfAvoidance : Bool
  boardRequiresToReflectIncomeClearly : Bool
  deriving Repr, ToJson, FromJson

structure Required where
  excessDueAsInArticleBeginningWith18601 : Nat
  ftbMayApportionDeferredIncomeOrAssociatedDeductions : Bool
  deriving Repr, ToJson, DecidableEq

def items (x : Payment) : Required :=
  let (due, apportion) := CompanyGroupLaw.startupBalance
      ⟨true,x.adjustedLiabilityAfterOtherCredits,x.paymentOnThisAccount,x.incomeFromAnySourceReportedDeferred,
       x.boardRequiresForPreventionOfAvoidance,x.boardRequiresToReflectIncomeClearly⟩
  ⟨due,apportion⟩

def Obligations (p : Payment) (q : Required) :=
  min p.adjustedLiabilityAfterOtherCredits p.paymentOnThisAccount + q.excessDueAsInArticleBeginningWith18601 =
    p.adjustedLiabilityAfterOtherCredits ∧
  (q.ftbMayApportionDeferredIncomeOrAssociatedDeductions = true ↔
    (p.boardRequiresToReflectIncomeClearly ∨ p.boardRequiresForPreventionOfAvoidance) ∧
      p.incomeFromAnySourceReportedDeferred)

theorem credit_once (x : Payment) (r : Required) : items x = r ↔ Obligations x r := by
  cases r
  simp [items,CompanyGroupLaw.startupBalance,Obligations]
  grind

def adjustmentGap := "核实经营转换、年度起止或开业后短纳税期的纪录"

def payment (x : Payment) :=
  requireFacts x.period.known adjustmentGap <| assess x.period.reached false (items x)

def PaymentDue (x : Payment) (y : Outcome Required) :=
  Supported x.period.known adjustmentGap (Determination (AdjustedByChapter x.period) False (Obligations x) y) y

theorem payment_and_deferral (x : Payment) (y : Outcome Required) :
    payment x = y ↔ PaymentDue x y :=
  supported Iff.rfl (determines (adjusted_year x.period) (by simp) (credit_once x) y)

def filingCosts := rule PaymentDue payment payment_and_deferral
   ⟨.changedToFranchiseTax (switchYear .commence),8840,4000,true,false,true⟩

theorem other_income_before_franchise :
    payment ⟨.changedToFranchiseTax (switchYear .commence),8840,4000,true,false,true⟩ =
      .ordinary ⟨4840,true⟩ ∧
    payment ⟨.changedToFranchiseTax (activeCalifornia nonfinancial),8840,4000,true,false,true⟩ =
      .outside := by decide +kernel

end Commencing
end TaxLaw.CheckCorporate
