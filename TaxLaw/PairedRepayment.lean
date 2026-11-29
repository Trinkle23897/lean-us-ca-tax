import TaxLaw.ExcludingPay
namespace TaxLaw.Assess
open Lean
open Personal
structure RestoredSide where
  excludes2024Cents : Nat
  tax2024Originally : Nat
  tax2024IfRemoved : Nat
  with2025Deduction : Nat
  without2025Deduction : Nat
  legalOrder : RestorationOrder
  creditOnReturn : Nat
  credited : Bool
  deriving DecidableEq,ToJson,Repr
def issue (s : Bool) (q : PaidBack) (before withItem : Output) : RestoredSide :=
  let r := twoYears s q before withItem
  let y := useLedger s r
  let reason := originalRight s r.basis
  let credit := reason == .eligible && y.choseCredit
  ⟨amountPaid q s,(earlier s q).reportedTax,(earlier s q).adjustedTax,r.withDeduction,r.withoutDeduction,
    if reason == .eligible then .treatment (priorAmount r) y [] else .noComparisonHere reason,
    if credit then priorAmount r else 0,credit⟩
def netSide (y : RestoredSide) :=
   (↑(if y.credited then y.without2025Deduction else y.with2025Deduction):Int) - y.creditOnReturn
def accepts (s : Bool) (q : PaidBack) (a b : Output) (useCredit : Bool) : Int :=
   if useCredit && amountPaid q s > 300000
   then (taxAt s a : Int) - (earlier s q).reportedTax + (earlier s q).adjustedTax
   else (taxAt s b : Int)
theorem matches_sections (s : Bool) (x : PaidBack) (a b : Output) :
    restoreOrder s (twoYears s x a b) = some (issue s x a b).legalOrder := by
  have h := (comparison_well_formed s x a b (exclusion_decreases x s)).1
  have noneRemain (c) : afterYears (twoYears s x a b) c = [] := by cases c <;> rfl
  simp [issue,restoreOrder,h,noneRemain];grind
theorem best_side (s : Bool) (q : PaidBack) (a b : Output) :
    netSide (issue s q a b) = min (accepts s q a b false) (accepts s q a b true) := by
  have p := exclusion_decreases q s
  have prev := (comparison_well_formed s q a b p).2
  have right : originalRight s (twoYears s q a b).basis = .eligible ↔ amountPaid q s > 300000 :=
    (may_restore ..).trans (ordinary_rule s q.repaid)
  have withLoss : backlog (twoYears s q a b) = 0 := rfl
  unfold netSide issue
  simp only [useLedger,prev,withLoss,compareClaims,accepts]
  split <;> simp_all [twoYears] <;> grind
structure CreditReturn where
  federal : RestoredSide
  state : RestoredSide
  selectedUSBeforeSchedule3 : Federal
  selectedCABeforePayment78 : California.StateLine
  netUS : Int
  netCA : Int
  totalAfterBothPayments : Int
  deriving Repr,ToJson
def pick (q : PaidBack) (a b : Output) : CreditReturn :=
   let u := issue false q a b
   let v := issue true q a b
   let fu := if u.credited then a.federal else b.federal
   let fc := if v.credited then a.california else b.california
   let us := fu.line.netTax - u.creditOnReturn
   let ca := fc.netTax - v.creditOnReturn
   ⟨u,v,fu,fc,us,ca,us+ca⟩
def restoredHousehold (q : PaidBack) : Except String CreditReturn := do
   if !supportedPay q then throw "Verify cash compensation, income history and elections. This path does not cover payroll tax recoveries, 540NR, separate returns or affected losses."
   let p ← prepare q.household
   let without ← checkOutput q.household p (compute q.household p)
   let withItems ← checkOutput q.household (stateWith q p) (currentWith q p)
   if !incomeOnly without || !incomeOnly withItems then
      throw "Additional tax, AMT or refundable credits require a complete separate recomputation."
   return pick q without withItems
end TaxLaw.Assess
