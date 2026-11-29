import TaxLaw.EntirePlanBalance
namespace TaxLaw.RetirementLaw
open Lean
/-- For a QDRO spouse the premise concerns the character of the
    employee's payment *if made*. Amount payable to the employee
    is not part of that payee's balance. The three categories
    of balance deductions are supplied separately to planBalance. -/
inductive Recipient where
  | participant | beneficiary
  | alternate (qdro currentOrFormerSpouse : Bool) (alternateBalanceWithoutEmployee : Nat)
  deriving Repr, DecidableEq, ToJson, FromJson

structure Distribution where
  group : PlanGroup
  cause : BecamePayable
  qualified401aExempt501Or403a : Bool
  recipient : Recipient
  paidFromThisBalanceInOneRecipientTaxYear : Nat
  portionSubjectTo72m5A : Bool
  deriving Repr, ToJson, FromJson

def forRecipient (x : Distribution) (balance : Nat) :=
  let paid := x.paidFromThisBalanceInOneRecipientTaxYear
  match x.recipient with
  | .participant | .beneficiary => paid == balance
  | .alternate order spouse share => order && spouse && paid == share &&
    share ≤ ((trusts x.group).map CreditSource.payableToAlternateUnderQDRO).sum

def lump (x : Distribution) : Option Bool := do
  let b ← planBalance x.group
  let ok ← causeOfPayment x.cause
  return ok && x.qualified401aExempt501Or403a && !x.portionSubjectTo72m5A &&
    x.paidFromThisBalanceInOneRecipientTaxYear > 0 && forRecipient x b

def PaidWhole (x : Distribution) (b : Nat) :=
  let paid := x.paidFromThisBalanceInOneRecipientTaxYear
  0 < paid ∧
  ((x.recipient ∈ [Recipient.participant,.beneficiary] ∧ b = paid) ∨
    (x.recipient = .alternate true true paid ∧
       paid ≤ ((trusts x.group).map CreditSource.payableToAlternateUnderQDRO).sum))

def LumpSum (x : Distribution) (v : Bool) :=
  ∃ b a, Entire x.group b ∧ HasCause x.cause a ∧
    (v ↔ a ∧ x.qualified401aExempt501Or403a ∧ ¬x.portionSubjectTo72m5A ∧ PaidWhole x b)

theorem payment_to_alternate (x : Distribution) (v : Bool) :
    lump x = some v ↔ LumpSum x v := by
  simp only [lump,Bind.bind,Pure.pure,Option.bind_eq_some_iff,entire_balance,four_triggers,
    Option.some.injEq,LumpSum]
  cases h:x.recipient <;> simp [forRecipient,PaidWhole,h] <;> grind

inductive Security where
  | shares | debt (bondOrDebenture registered coupon : Bool) | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure Securities where
  corporationIsEmployerOr424ParentOrSubsidiary : Bool
  instrument : Security
  totalAppreciation : Nat
  attributableToEmployeeExceptDeductible : Nat
  trustUnder402a : Bool
  distributionSubjectTo402c : Bool
  electedToIncludeOnReturn : Bool
  deriving Repr, ToJson, FromJson

def issuedSecurity (s : Securities) :=
  s.corporationIsEmployerOr424ParentOrSubsidiary &&
    match s.instrument with
    | .shares => true
    | .debt bond registered coupon => bond && (registered || coupon)
    | .other => false

/-- Exclusion under these two clauses only. Neither a §402(c)
    rollover nor the price and tax of the later sale is calculated here. -/
def excludedNUA (x : Distribution × Securities) : Option Nat := do
  let s := x.2
  let all ← lump x.1
  if s.attributableToEmployeeExceptDeductible > s.totalAppreciation then none
  else if !issuedSecurity s || x.1.portionSubjectTo72m5A then some 0
  else if all then some (if s.electedToIncludeOnReturn then 0 else s.totalAppreciation)
  else some (if s.trustUnder402a && !s.distributionSubjectTo402c then s.attributableToEmployeeExceptDeductible else 0)

def EmployerSecurity (s : Securities) :=
  s.corporationIsEmployerOr424ParentOrSubsidiary ∧
    (s.instrument = .shares ∨
      ∃ reg cp, s.instrument = .debt true reg cp ∧ (reg ∨ cp))

theorem parent_debt_or_shares (s : Securities) : issuedSecurity s ↔ EmployerSecurity s := by
  cases k:s.instrument <;> simp [issuedSecurity,EmployerSecurity,k]; grind

def Unrealized (x : Distribution × Securities) (n : Nat) :=
  let s := x.2
  s.attributableToEmployeeExceptDeductible ≤ s.totalAppreciation ∧
  ∃ all, LumpSum x.1 all ∧
    ((EmployerSecurity s ∧ ¬x.1.portionSubjectTo72m5A ∧
       (if all then n = if s.electedToIncludeOnReturn then 0 else s.totalAppreciation
        else n = if s.trustUnder402a ∧ ¬s.distributionSubjectTo402c then s.attributableToEmployeeExceptDeductible else 0)) ∨
      ((¬EmployerSecurity s ∨ x.1.portionSubjectTo72m5A) ∧ n = 0))

theorem appreciation_on_partial (x : Distribution × Securities) (n : Nat) :
    excludedNUA x = some n ↔ Unrealized x n := by
  simp only [excludedNUA,Unrealized,←parent_debt_or_shares,←payment_to_alternate]
  cases lump x.1 <;> simp <;> grind

def inherited (day : Nat) : Distribution :=
  ⟨samePensions,oldEmployee day,true,.beneficiary,80000,false⟩
def companyStock (n : Nat) (elect : Bool) : Distribution × Securities :=
  ({(inherited 1) with paidFromThisBalanceInOneRecipientTaxYear := n},
   ⟨true,.shares,25000,4000,true,false,elect⟩)
end TaxLaw.RetirementLaw
