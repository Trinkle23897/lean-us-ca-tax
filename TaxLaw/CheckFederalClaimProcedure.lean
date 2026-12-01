import TaxLaw.CheckAlternatives
import TaxLaw.LargeAndTentativeRefunds

namespace TaxLaw.CheckFederalClaimProcedure
open Lean StatutoryCheck

open ReleaseRefund Procedure Merchants ReturnsAndCollectionLaw

inductive MissingID
  | child24 | education25A | senior151 | tip224 | overtime225 | discharge108 | account6434
  deriving Repr, ToJson, FromJson, DecidableEq

structure Abatement where
  upgradedNoticeRequired : Bool
  timelyRequestRequiresAbatementAndDeficiencyOnReassessment : Bool
  suspendCollectionByLevyOrCourt : Bool
  deriving DecidableEq, Repr, ToJson

structure ErrorNotice where
  omission : MissingID
  otherwiseDueOnThisReturn : Bool
  noticeSent : California.Date
  effectiveDaysAfterNotice : Nat
  abatementRequested : Bool
  deriving Repr, ToJson, FromJson

def errorNotice (x : ErrorNotice) : Outcome (Abatement) :=
  if !x.otherwiseDueOnThisReturn || x.omission == .discharge108 || x.omission == .account6434 then .outside
  else if !x.noticeSent.valid then .needs "Notice sent date"
  else
    let timely := decide (x.effectiveDaysAfterNotice ≤ 60)
    .ordinary ⟨decide (x.noticeSent.stamp > 20261125), timely && x.abatementRequested, timely⟩

def errorNoticeLaw (x : ErrorNotice) (y : Outcome (Abatement)) :=
  if x.otherwiseDueOnThisReturn ∧
      x.omission ∈ [MissingID.child24,.education25A,.senior151,.tip224,.overtime225] then
    if x.noticeSent.valid then
      let upgrade := decide (20261126 ≤ x.noticeSent.stamp)
      if x.effectiveDaysAfterNotice < 61 then y = .ordinary ⟨upgrade,x.abatementRequested,true⟩
      else y = .ordinary ⟨upgrade,false,false⟩
    else y = .needs "Notice sent date"
  else y = .outside

theorem errorNotice_agrees (x : ErrorNotice) (y : Outcome (Abatement)) :
    errorNotice x = y ↔ errorNoticeLaw x y := by
  have u : (20261126 ≤ x.noticeSent.stamp) = (x.noticeSent.stamp > 20261125) := by apply propext; omega
  have c : (x.omission ∈ [MissingID.child24,.education25A,.senior151,.tip224,.overtime225]) =
      (x.omission ≠ .discharge108 ∧ x.omission ≠ .account6434) := by cases x.omission <;> simp
  by_cases a : x.effectiveDaysAfterNotice ≤ 60 <;> simp [errorNotice,errorNoticeLaw,a,u,c] <;> grind

def errorNoticeRule := rule errorNoticeLaw errorNotice errorNotice_agrees ⟨.senior151,true,⟨2026,11,26⟩,60,true⟩

structure Delinquent where
  unpaidTaxDollars : Nat
  monthsFilingLate : Nat
  monthsPaymentLate : Nat
  filedOver60DaysLate : Bool
  excusedFiling : Bool
  excusedPayment : Bool
  deriving Repr, ToJson, FromJson

def delinquent (x : Delinquent) : Outcome (Nat × Nat) :=
  let f := if x.excusedFiling then 0 else min x.monthsFilingLate 5
  let p := if x.excusedPayment then 0 else min x.monthsPaymentLate 50
  let floor := if x.filedOver60DaysLate && f != 0 then 200 * min 525 x.unpaidTaxDollars else 0
  .ordinary (max floor ((10*f - min f p)*x.unpaidTaxDollars),p*x.unpaidTaxDollars)

def delinquentLaw (x : Delinquent) (y : Outcome (Nat × Nat)) :=
  let f := min 5 (if x.excusedFiling then 0 else x.monthsFilingLate)
  let p := min 50 (if x.excusedPayment then 0 else x.monthsPaymentLate)
  let normal := (9*f+(f-p))*x.unpaidTaxDollars
  let floor := if f > 0 ∧ x.filedOver60DaysLate then min (x.unpaidTaxDollars*200) 105000 else 0
  y = .ordinary (max normal floor,x.unpaidTaxDollars*p)

theorem delinquent_agrees (x : Delinquent) (y : Outcome (Nat × Nat)) :
    delinquent x = y ↔ delinquentLaw x y := by
  have h (f p : Nat) : 10*f-min f p = 9*f+(f-p) := by omega
  have m (b : Bool) (t c : Nat) : min c (if b then 0 else t) = if b then 0 else min t c := by
    cases b <;> simp [Nat.min_comm]
  have z (a : Nat) : 200*min 525 a = min (a*200) 105000 := by omega
  simp only [delinquent,delinquentLaw,h,z]
  simp only [m]
  simp [Nat.mul_comm,Nat.max_comm]; grind

def delinquentRule := rule delinquentLaw delinquent delinquent_agrees ⟨2000,3,3,true,false,false⟩

abbrev Carry := Adjustment

def normal (x : Carry) :=
  let q := x.application
  q.lossYearClose.year == 2025 && x.unconsolidatedOrdinaryTiming &&
    [q.lossYearClose,q.extendedReturnDue,q.returnFiled,q.filed].all (·.valid) &&
    q.lossYearClose.stamp < q.extendedReturnDue.stamp && q.lossYearClose.stamp < q.returnFiled.stamp

def carry (x : Carry) : Outcome (California.Date × Bool × Distribution6411) :=
  let q := x.application
  if !normal x then .needs "Ordinary 2025 carryback and filing dates"
  else if timelyTentative q then
    let last := days 90 (Remedy.laterDate q.filed (monthEndAfter q.extendedReturnDue 0))
    .ordinary (last,q.materialOmissionOrErrorNotCorrectable,disburse6411 x)
  else .outside

def carryLaw (x : Carry) (y : Outcome (California.Date × Bool × Distribution6411)) :=
  let q := x.application
  if normal x then
    if q.coveredVerifiedGeneralCarryback ∧ q.returnFiled.stamp ≤ q.filed.stamp ∧
        q.filed.stamp ≤ (months q.lossYearClose 12).stamp then
      let a := x.determinedDecreaseCents
      let b := x.unpaidAffectedTaxIncluding6164
      let d := x.unsatisfiedPrior6164AfterFirstStep
      let last := days 90 (Remedy.laterDate q.filed (monthEndAfter q.extendedReturnDue 0))
      y = .ordinary (last,q.materialOmissionOrErrorNotCorrectable,⟨min a b,min (a-b) d,a-(b+d)⟩)
    else y = .outside
  else y = .needs "Ordinary 2025 carryback and filing dates"

theorem carry_agrees (x : Carry) (y : Outcome (California.Date × Bool × Distribution6411)) :
    carry x = y ↔ carryLaw x y := by
  have k : disburse6411 x = ⟨min x.determinedDecreaseCents x.unpaidAffectedTaxIncluding6164,
    min (x.determinedDecreaseCents-x.unpaidAffectedTaxIncluding6164) x.unsatisfiedPrior6164AfterFirstStep,
    x.determinedDecreaseCents-(x.unpaidAffectedTaxIncluding6164+x.unsatisfiedPrior6164AfterFirstStep)⟩ := by
    simp [disburse6411,FilingCredit.distribute]; omega
  simp [carry, carryLaw, timelyTentative, k]; grind

def carryRule := rule carryLaw carry carry_agrees (yrEndCarry ⟨2026,12,31⟩)

theorem postmark_and_minimum :
    errorNotice ⟨.education25A,true,⟨2026,11,25⟩,60,true⟩ = .ordinary ⟨false,true,true⟩ ∧
    errorNotice ⟨.education25A,true,⟨2026,11,26⟩,61,true⟩ = .ordinary ⟨true,false,false⟩ ∧
    delinquent ⟨2000,3,3,true,false,false⟩ = .ordinary (105000,6000) := by decide +kernel

end TaxLaw.CheckFederalClaimProcedure
