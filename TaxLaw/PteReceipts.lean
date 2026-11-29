import TaxLaw.PteRecompute
namespace TaxLaw.PteLedger
open Lean
open Quoted
open PassThrough
structure Facts where
  owner : OwnerBill.Facts
  record : Evidence
  cashDeductibleCompanyOutlaysConfirmed : Bool
  broughtForward : List Lot
  creditConditions : Status
  deriving FromJson,ToJson,Repr

def current (b : SoleBusiness) := Portion.rounded 93 1000 b.profitBeforeEntityStateTaxes

def agrees (b : SoleBusiness) (a : Assessment) :=
  b.memberElects && a.prepaymentAndFilingPass && b.timelyOriginalReturnElection &&
    b.timelyJunePayment == a.firstByDeadline && b.deductiblePtePaid == a.paidDuring2025 &&
    a.otherwiseDueShort == 0 && a.totalDesignated == current b

theorem admitted (b : SoleBusiness) (e : Evidence) (la ext : Bool)
    (h : agrees b (assess b.priorPte (current b) e la ext)) :
    OwnerBill.timely b ∧ electedTax b = some (current b) ∧
      b.deductiblePtePaid = thisCashYear e.deposits ∧
      current b ≤ byDate payBalance e.deposits := by
  simp only [agrees,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨elected,gate⟩,f⟩,money⟩,cash⟩,balance⟩,_⟩ := h
  have lower := (installment_rule _ _ _ _ _).mp gate
  have timely : OwnerBill.timely b := by
    simp only [OwnerBill.timely,Bool.and_eq_true,decide_eq_true_eq,money,assess]
    exact ⟨⟨f,lower.2.2.1⟩,lower.2.2.2⟩
  refine ⟨timely,by simp [OwnerBill.one_election,elected,timely,current],cash,?_⟩
  change current b - byDate payBalance e.deposits = 0 at balance
  omega

def claims (x : Facts) :=
  x.broughtForward ++ [Lot.mk false 2025 (current x.owner.company)]

def noMiscash (r : Evidence) :=
  r.deposits.all (fun p => p.book != .elective || p.taxYear == 2025 || p.cashPaid.year != 2025)

def canLink (x : Facts) (a : Assessment) :=
  agrees x.owner.company a && x.owner.company.corporateActivity.daysInYear == 365 &&
  x.cashDeductibleCompanyOutlaysConfirmed && noMiscash x.record

structure Combined where
  assessment : Assessment
  beforeCarry : OwnerBill.Result
  afterCarry : Joint
  personalAndEntityIncomeTaxes : Int
  deriving Repr,ToJson

def file (x : Facts) : Except String Combined := do
  let b := x.owner.company
  let a ← check b.priorPte (current b) x.record
  if !canLink x a then
    throw "Review eligibility, original election, balances, overpayment or 2025 deductible cash"
  let first ← OwnerBill.file x.owner
  let z ← personal x.creditConditions (claims x) first.final.income.taxes
  return ⟨a,first,z,z.income.netTax+first.entity.franchise+first.entity.electiveTax⟩

theorem separated (x : Facts) (r : Combined) (ok : file x = .ok r) :
    check x.owner.company.priorPte (current x.owner.company) x.record = .ok r.assessment ∧
    canLink x r.assessment ∧ OwnerBill.file x.owner = .ok r.beforeCarry ∧
    personal x.creditConditions (claims x) r.beforeCarry.final.income.taxes = .ok r.afterCarry ∧
    r.personalAndEntityIncomeTaxes =
      r.afterCarry.income.netTax+r.beforeCarry.entity.franchise+r.beforeCarry.entity.electiveTax := by
  unfold file at ok; dsimp only at ok
  cases h : check x.owner.company.priorPte (current x.owner.company) x.record <;>
    simp only [h,Bind.bind,Except.bind] at ok
  · contradiction
  rename_i a
  split at ok <;> try contradiction
  rename_i linked
  cases k : OwnerBill.file x.owner <;> simp only [k] at ok
  · contradiction
  rename_i first
  cases j : personal x.creditConditions (claims x) first.final.income.taxes <;>
    simp only [j] at ok
  · contradiction
  cases ok
  exact ⟨rfl,by simpa using linked,rfl,j,rfl⟩
end TaxLaw.PteLedger
