import TaxLaw.MarketEntries
import TaxLaw.Multiemployer

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

structure Liquidity4971 where
  shortfall : Nat
  amountPaidWithTimelyInstallment : Nat
  followingConsecutiveShortQuarters : Nat
  secondTaxAlreadyPaid : Bool := false
  grantedWaiverCents : Nat := 0
  deriving Repr, ToJson, FromJson

def liquidityBase (q : Liquidity4971) := q.shortfall-q.amountPaidWithTimelyInstallment
def liquidityFirst (q : Liquidity4971) :=
  if q.secondTaxAlreadyPaid then 0 else 10*liquidityBase q
def liquiditySecond (q : Liquidity4971) :=
  if q.secondTaxAlreadyPaid || q.followingConsecutiveShortQuarters < 4 then 0 else 100*liquidityBase q
def liquidity4971 (q : Liquidity4971) := liquidityFirst q+liquiditySecond q-q.grantedWaiverCents

structure PensionShortage where
  financials : EmployeePlan.Financials
  liquidity : Option Liquidity4971 := none
  assessment : Option California.Date := none
  noticeMailed : Option California.Date := none
  controlledEmployerGroup : Bool := false
  certifiedThreeYearFailure : Bool := false
  -- Granted relief only, confined to (g)(2)/(3) or (h).
  improvementWaiverCents : Nat := 0
  restorationWaiverCents : Nat := 0
  deriving Repr, ToJson, FromJson

def closes4971 (x : PensionShortage) : Option California.Date :=
  match x.assessment, x.noticeMailed with
  | none, d | d, none => d
  | some a, some n => some (if a.stamp ≤ n.stamp then a else n)

def chargeFunding (x : PensionShortage) : Option Nat := do
  let a ← (EmployeePlan.fundReview x.financials).toOption
  guard (x.liquidity.isNone || a.multiStatus.isNone)
  let base := a.firstExciseCents+a.secondExciseCents
  let waiverBase := a.lateContributionTaxCents +
    if x.financials.requiredBenchmarkIfFailed.isSome then base else 0
  guard (x.improvementWaiverCents ≤ waiverBase &&
    (x.restorationWaiverCents == 0 || (a.needsCSECRestoration && x.restorationWaiverCents ≤ a.sponsorLateTaxCents)))
  return base + a.sponsorLateTaxCents + a.lateContributionTaxCents +
    (x.liquidity.map liquidity4971).getD 0 - x.improvementWaiverCents-x.restorationWaiverCents

def shortageRows (x : PensionShortage) : TradeRows :=
  let y := x.financials
  let a := EmployeePlan.taxes y
  let ok := (chargeFunding x).isSome
  let company := a.generalRequirementBeforeOffsets.isSome
  let multi := a.multiStatus.isSome
  let csec := !company && !multi
  let first (b : Bool) := ratioIf (ok && b) a.firstExciseCents 100
  let extra (b : Bool) := ratioIf (ok && b) a.secondExciseCents 100
  let ended := closes4971 x
  let endDay := ended.getD ⟨2025,12,31⟩
  let q := x.liquidity.getD ⟨0,0,0,false,0⟩
  let liquidity := ok && x.liquidity.isSome
  let status := a.multiStatus.getD .normal
  let critical := EmployeePlan.rehab status
  let missed := ok && multi && y.requiredBenchmarkIfFailed.isSome
  let deficiency (b : Bool) := valueIf (missed && b) a.chargeBase
  let late := ok && y.sponsorDaysLate > 0
  let sponsor := ratioIf (late && critical) a.sponsorLateTaxCents 100

  List.flatten
    [[[first true, checkIf (!ok) "Verify plan classification and actuarial adjustments"],
      [first company],
      [first multi],
      [first csec],
      [extra true],
      [extra company],
      [extra multi],
      [extra csec],
      [extra true],
      [valueIf ok a.chargeBase],
      [valueIf (ok && multi) a.minimumRemaining],
      [valueIf ok y.uncorrectedAtClosedTaxPeriod],
      [dateIf ended.isSome endDay],
      [dateIf (ended.isSome && x.noticeMailed == ended) endDay],
      [dateIf (ended.isSome && x.assessment == ended) endDay],
      [valueIf (ok && company) a.chargeBase],
      [checkIf company "Apply payments to earliest arrears first"],
      [valueIf (ok && csec) a.minimumRemaining]],
     List.replicate 3 [countIf (a.firstExciseCents > 0 || a.secondExciseCents > 0) 60],
     [[traceIf ok "Employer responsible under 412(a)(2)"],
      [traceIf (ok && x.controlledEmployerGroup) "Joint and several under (a), (b), (f), (g)"],
      [traceIf (ok && x.controlledEmployerGroup) "Joint and several under (a), (b), (f), (g)"],
      [ratioIf liquidity (liquidityFirst q) 100],
      [valueIf liquidity q.shortfall],
      [valueIf liquidity q.amountPaidWithTimelyInstallment],
      [ratioIf liquidity (liquiditySecond q) 100],
      [checkIf liquidity "Use section 430 or 433 measures"],
      [valueIf (liquidity && q.secondTaxAlreadyPaid) 0]],
     List.replicate 4 [ratioIf (liquidity && q.grantedWaiverCents > 0) q.grantedWaiverCents 100],
     [[traceIf (ok && multi) "Check improvement and rehabilitation"],
      [first (critical && !missed)],
      [traceIf (multi && !critical && status != .normal) "Additional tax"]],
     List.replicate 3 [ratioIf (ok && multi) a.lateContributionTaxCents 100],
     [[deficiency true],
      [deficiency (status == .serious)],
      [deficiency critical],
      [deficiency (critical && !x.certifiedThreeYearFailure)],
      [deficiency (critical && x.certifiedThreeYearFailure)],
      [deficiency true],
      [sponsor],
      [sponsor],
      [ratioIf (late && critical) (a.minimumRemaining : Int) 20],
      [valueIf (late && critical) (1100*y.sponsorDaysLate : Nat)],
      [sponsor],
      [sponsor],
      [ratioIf (ok && multi) x.improvementWaiverCents 100],
      [checkIf multi "Apply section 432 conditions"],
      [ratioIf (late && a.needsCSECRestoration) a.sponsorLateTaxCents 100],
      [ratioIf (late && a.needsCSECRestoration) a.sponsorLateTaxCents 100],
      [ratioIf (ok && a.needsCSECRestoration) x.restorationWaiverCents 100],
      [ratioIf (late && a.needsCSECRestoration) a.sponsorLateTaxCents 100],
      [traceIf ok "Section 275 denies deduction"]]]


def criticalShortage : PensionShortage :=
  {financials := EmployeePlan.unionPlan 5500 4000}

theorem liquidity_needs_five_quarters :
    liquidity4971 ⟨1000,200,3,false,0⟩ = 8000 ∧
    liquidity4971 ⟨1000,200,4,false,0⟩ = 88000 ∧
    liquidity4971 ⟨1000,200,4,true,0⟩ = 0 := by decide +kernel

end TaxLaw.BusinessCreditsLaw
