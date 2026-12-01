import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalMinimumScope

namespace TaxLaw.CheckFederalMinimumCompany
open Lean StatutoryCheck

open CheckFederalMinimumScope (Scope Company)
open CheckFederalMinimumCredits (Regular Comparison)

-- §59(l). Record only §901-eligible taxes, paid or accrued and
-- taken into account on the relevant applicable financial statement.
-- Carryovers are the unused amounts from the five prior tax years.
structure ForeignChoice where
  directEligible : Nat
  cfcProRataEligible : Nat
  cfcAdjustment56Ac3 : Nat
  unusedAfterRedetermination : List Nat
  deriving Repr, ToJson, FromJson

def creditFor (k : Company) (q : ForeignChoice) :=
  let row : Alt.ForeignCredit :=
    ⟨k == .domestic,q.directEligible,q.cfcProRataEligible,q.unusedAfterRedetermination⟩
  (Alt.credit59 true q.cfcAdjustment56Ac3 row).total

def allowance (k : Company) (q : ForeignChoice) :=
  let direct := if k = .domestic then q.directEligible else 0
  let limit := (q.cfcAdjustment56Ac3*15+50)/100
  direct+min (q.unusedAfterRedetermination.sum+q.cfcProRataEligible) limit

theorem foreign_credits (k : Company) (q : ForeignChoice) :
    creditFor k q = allowance k q := by
  simp [creditFor,allowance,Alt.credit59,Nat.mul_comm]
  omega

structure Statement where
  afsi56ABeforeLoss : Int
  availableFinancialStatementLoss : Nat
  elected901 : Option ForeignChoice
  deriving Repr, ToJson, FromJson

def net (s : Statement) :=
  s.afsi56ABeforeLoss.toNat - min s.availableFinancialStatementLoss (Corp.eighty s.afsi56ABeforeLoss.toNat)

def minimumGross (s : Statement) := Corp.tentative true s.afsi56ABeforeLoss s.availableFinancialStatementLoss 0

def afterLoss (s : Statement) :=
  let positive := s.afsi56ABeforeLoss.toNat
  max (positive - s.availableFinancialStatementLoss) (positive - (80*positive+50)/100)

theorem books_before_credit (s : Statement) :
    net s = afterLoss s ∧ minimumGross s = (afterLoss s*15+50)/100 := by
  have h : net s = afterLoss s := by
    simp only [net,afterLoss,Corp.eighty]
    omega
  refine ⟨h,?_⟩
  simp [minimumGross,Corp.tentative,←h,net,Nat.mul_comm]

structure Facts where
  scope : Scope
  grossRegular : Nat
  regular : Regular
  tax59A : Nat
  statement : Option Statement
  deriving Repr, ToJson, FromJson

structure Assessment where
  postLossAFSI : Option Nat
  tax : Comparison
  deriving Repr, DecidableEq, ToJson

def threshold := "核对用于 §59(k) 的测试年、对应报表、前身、境外集团及有效解除日期。超过简化门槛须重做完整测试。"
def accounts := "核对本年 §56A 调整后财务所得、财务亏损余额及 §59(l) 抵免。"
def window := "CFC 的 CAMT 外国税额最多结转五个纳税年度。"

def assess (x : Facts) (s : Statement) : Assessment :=
  let ftc := (s.elected901.map (creditFor x.scope.company)).getD 0
  let regular := CheckFederalMinimumCredits.comparable x.regular x.grossRegular
  ⟨some (net s), CheckFederalMinimumCredits.impose (minimumGross s) ftc regular x.tax59A 12⟩

def liability (x : Facts) (s : Statement) : Assessment :=
  let gross := (afterLoss s*15+50)/100
  let credit := (s.elected901.map (allowance x.scope.company)).getD 0
  let reg := CheckFederalMinimumCredits.withoutIncreases x.regular x.grossRegular
  ⟨some (afterLoss s),CheckFederalMinimumCredits.charged gross credit reg x.tax59A 12⟩

theorem compare_with_beat (x : Facts) (s : Statement) : assess x s = liability x s := by
  have k : creditFor x.scope.company = allowance x.scope.company := funext (foreign_credits _)
  simp [assess,liability,books_before_credit,k,CheckFederalMinimumCredits.additional_only,
    CheckFederalMinimumCredits.unaveraged_tax]

def validCredit (s : Statement) :=
  s.elected901.all (fun q => q.unusedAfterRedetermination.length ≤ 5)

def run (x : Facts) : Outcome Assessment :=
  if x.scope.opening.year != 2025 then .outside
  else match CheckFederalMinimumScope.decideScope x.scope with
    | none => .needs threshold
    | some false => .special ⟨none,CheckFederalMinimumCredits.impose 0 0
        (CheckFederalMinimumCredits.comparable x.regular x.grossRegular) 0 12⟩
    | some true => match x.statement with
      | none => .needs accounts
      | some s => if validCredit s then .ordinary (assess x s) else .needs window

def law (x : Facts) (y : Outcome Assessment) : Prop :=
  if x.scope.opening.year = 2025 then
    match CheckFederalMinimumScope.scopeDue x.scope with
    | none => y = .needs threshold
    | some false => y = .special ⟨none,⟨0,0,0,
        CheckFederalMinimumCredits.withoutIncreases x.regular x.grossRegular,0⟩⟩
    | some true =>
      (x.statement = none ∧ y = .needs accounts) ∨
        ∃ s, x.statement = some s ∧ ((validCredit s ∧ y = .ordinary (liability x s)) ∨
          (¬validCredit s ∧ y = .needs window))
  else y = .outside

theorem agrees (x : Facts) (y : Outcome Assessment) : run x = y ↔ law x y := by
  simp only [run,law,←CheckFederalMinimumScope.whole_lookback,compare_with_beat,
    CheckFederalMinimumCredits.unaveraged_tax]
  by_cases p : x.scope.opening.year = 2025
  · simp only [p, ↓reduceIte]
    cases CheckFederalMinimumScope.decideScope x.scope with
    | none => simp [eq_comm]
    | some b =>
      cases b <;> cases x.statement <;>
        simp [CheckFederalMinimumCredits.impose,Corp.additional] <;> grind
  · simp [p]; exact eq_comm

def company : Facts :=
  ⟨CheckFederalMinimumScope.formed 50000000,6000000,{foreign27 := 600000},1500000,
    some ⟨100000000,40000000,some ⟨200000,900000,4000000,[]⟩⟩⟩

theorem cfc_ceiling_and_beat :
    run company = .ordinary ⟨some 60000000,⟨9000000,800000,8200000,6900000,1300000⟩⟩ ∧
    run {company with scope := {company.scope with company := .regulatedFund},statement := none} =
      .special ⟨none,⟨0,0,0,5400000,0⟩⟩ ∧
    run {company with statement := none} = .needs accounts ∧
    net ⟨100000000,100000000,none⟩ = 20000000 := by decide +kernel

end TaxLaw.CheckFederalMinimumCompany
