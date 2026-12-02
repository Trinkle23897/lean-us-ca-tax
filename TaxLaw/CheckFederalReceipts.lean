import TaxLaw.StatutoryCheck
import TaxLaw.FamilyBenefits
import TaxLaw.DeductionOrder

namespace TaxLaw.CheckFederalReceipts

open Lean StatutoryCheck

inductive Acquisition where
  | gift | bequest | devise | inheritance | other | unresolved
  deriving Repr, ToJson, FromJson

/-- Each cent belongs to exactly one component. For a specified bequest that
    would otherwise count as income, enter the payment count under §1.663(a)-1(c).
    Ascertainability, proper payment and the other §1.663(a)-1(b) tests precede entry. -/
inductive Part where
  | property (cents : Nat)
  | subsequentIncome (cents : Nat)
  | incomeRight (cents : Nat)
  | installments (principal income : Nat)
  | beneficiaryIncomeJ (cents : Nat)
  | specifiedOtherwiseIncome (cents countedInstallments : Nat) (incomeOnly : Bool)
  | taxedToGrantorOrAssignor (cents : Nat)
  deriving Repr, ToJson, FromJson

structure Receipt where
  acquisition : Acquisition
  byOrForEmployer : Bool
  toOrForEmployee : Bool
  parts : List Part
  deriving Repr, ToJson, FromJson

def recipientAmount : Part → Nat
  | .property n | .subsequentIncome n | .incomeRight n | .beneficiaryIncomeJ n
  | .specifiedOtherwiseIncome n _ _ => n
  | .installments p i => p + i
  | .taxedToGrantorOrAssignor _ => 0

def attributedElsewhere : Part → Nat
  | .taxedToGrantorOrAssignor n => n
  | _ => 0

def incomePart : Part → Nat
  | .subsequentIncome n | .incomeRight n | .beneficiaryIncomeJ n | .installments _ n => n
  | .specifiedOtherwiseIncome n k b => if b || k > 3 then n else 0
  | .property _ | .taxedToGrantorOrAssignor _ => 0

def principal : Part → Nat
  | .property p | .installments p _ => p
  | .specifiedOtherwiseIncome n k false => if k ≤ 3 then n else 0
  | _ => 0

theorem split_receipts (ps : List Part) :
    (ps.map recipientAmount).sum = (ps.map principal).sum + (ps.map incomePart).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    cases p with
    | specifiedOtherwiseIncome n k b =>
      have terms : (if k ≤ 3 then n else 0) + (if 3 < k then n else 0) = n := by
        split <;> split <;> omega
      cases b <;> simp [recipientAmount, principal, incomePart] <;> omega
    | _ => simp [recipientAmount, principal, incomePart] <;> omega

def legacyGift (r : Receipt) : HealthPay.Gift :=
  let obtained := match r.acquisition with
    | .gift | .bequest | .devise | .inheritance => true
    | .other | .unresolved => false
  ⟨obtained, r.byOrForEmployer && r.toOrForEmployee,
    (r.parts.map recipientAmount).sum, (r.parts.map incomePart).sum⟩

structure GiftResult where
  excludedBy102 : Nat
  notExcludedBy102 : Nat
  taxedToGrantorOrAssignor : Nat
  separateProvisions : List String
  deriving DecidableEq, Repr, ToJson

def needOrigin := "Character of receipt, including the transferor's predominant motive"

def giftRun (r : Receipt) : Outcome GiftResult :=
  let x := legacyGift r
  let excluded := HealthPay.giftPart x
  let result (targets : List String) : GiftResult :=
    ⟨excluded, x.totalValue - excluded, (r.parts.map attributedElsewhere).sum, targets⟩
  if x.transferredByOrForEmployerToEmployee then .special (result ["US:74/c","US:132/e"])
  else match r.acquisition with
    | .other => .outside
    | .unresolved => .needs needOrigin
    | _ => .ordinary (result [])

def giftExpected (r : Receipt) : Outcome GiftResult :=
  let p := (r.parts.map principal).sum
  let i := (r.parts.map incomePart).sum
  let g := (r.parts.map attributedElsewhere).sum
  if r.byOrForEmployer ∧ r.toOrForEmployee then .special ⟨0, p+i, g, ["US:74/c","US:132/e"]⟩
  else match r.acquisition with
    | .gift | .bequest | .devise | .inheritance => .ordinary ⟨p,i,g,[]⟩
    | .other => .outside
    | .unresolved => .needs needOrigin

theorem gift_exact (r : Receipt) : giftRun r = giftExpected r := by
  rcases r with ⟨a,b,c,ps⟩
  cases b <;> cases c <;> cases a <;>
    simp [giftRun, giftExpected, legacyGift, HealthPay.giftPart, split_receipts]

def giftLaw (r : Receipt) (y : Outcome GiftResult) := y = giftExpected r

theorem gift_agrees (r : Receipt) (y : Outcome GiftResult) :
    giftRun r = y ↔ giftLaw r y := by
  simp only [gift_exact, giftLaw, eq_comm]

def giftSample : Receipt := ⟨.bequest,false,false,[.installments 830000 170000]⟩
def gift : Rule := rule giftLaw giftRun gift_agrees giftSample

theorem installment_boundary :
    let test := fun k b => gift.run { giftSample with parts := [.specifiedOtherwiseIncome 1000000 k b] }
    test 3 false = .ordinary ⟨1000000,0,0,[]⟩ ∧ test 4 false = .ordinary ⟨0,1000000,0,[]⟩ ∧
    test 3 true = .ordinary ⟨0,1000000,0,[]⟩ ∧
    gift.run giftSample = .ordinary ⟨830000,170000,0,[]⟩ := ⟨rfl, rfl, rfl, rfl⟩

theorem employer_and_assignment :
    gift.run ⟨.unresolved,true,true,[.property 1000000]⟩ =
      .special ⟨0,1000000,0,["US:74/c","US:132/e"]⟩ ∧
    gift.run ⟨.unresolved,true,false,[.property 1000000]⟩ = .needs needOrigin ∧
    gift.run ⟨.gift,false,false,[.property 830000,.taxedToGrantorOrAssignor 170000]⟩ =
      .ordinary ⟨830000,0,170000,[]⟩ := ⟨rfl, rfl, rfl⟩

inductive Schedule where
  | one | two | other
  deriving DecidableEq, Repr, ToJson, FromJson

structure StateLaw where
  businessConductedHere : Bool
  sameTradeProhibited : Bool
  deriving DecidableEq, Repr, ToJson, FromJson

/-- One identified trade or business. Costs of goods sold are already
    reflected in gross income, outside the separately claimed deductions. -/
structure Claim where
  paidOrIncurredYear : Nat
  inCarryingOnBusiness : Bool
  businessOrItsActivitiesConstituteTrafficking : Bool
  schedule : Schedule
  federallyProhibited : Bool
  states : List StateLaw
  deductionCents : Nat
  creditCents : Nat
  deriving Repr, ToJson, FromJson

def legacyClaim (x : Claim) : Expense.Regulated :=
  ⟨x.paidOrIncurredYear, x.businessOrItsActivitiesConstituteTrafficking && x.schedule != .other,
   x.federallyProhibited || x.states.any (fun s => s.businessConductedHere && s.sameTradeProhibited),
   false, x.deductionCents, x.creditCents⟩

/-- A pair gives the federal deduction and credit denied by §280E, in cents. -/
def claimRun (x : Claim) : Outcome (Nat × Nat) :=
  if x.paidOrIncurredYear ≠ 2025 ∨ !x.inCarryingOnBusiness then .outside
  else
    let r := legacyClaim x
    let lost := Expense.denied false r
    if Expense.blocked r then .special lost else .ordinary lost

def claimExpected (x : Claim) : Outcome (Nat × Nat) :=
  if x.paidOrIncurredYear = 2025 ∧ x.inCarryingOnBusiness then
    if x.businessOrItsActivitiesConstituteTrafficking ∧ (x.schedule = .one ∨ x.schedule = .two) ∧
       (x.federallyProhibited ∨ ⟨true,true⟩ ∈ x.states) then
      .special (x.deductionCents, x.creditCents)
    else .ordinary (0,0)
  else .outside

theorem local_prohibition (ss : List StateLaw) :
    ss.any (fun s => s.businessConductedHere && s.sameTradeProhibited) ↔ ⟨true,true⟩ ∈ ss := by
  induction ss with
  | nil => simp
  | cons s xs ih =>
    rcases s with ⟨a,b⟩
    cases a <;> cases b <;> simp [ih]

theorem claim_exact (x : Claim) : claimRun x = claimExpected x := by
  have member : (x.schedule != .other) = true ↔ x.schedule = .one ∨ x.schedule = .two := by
    cases x.schedule <;> decide
  have h : Expense.blocked (legacyClaim x) = true ↔
      x.businessOrItsActivitiesConstituteTrafficking ∧ (x.schedule = .one ∨ x.schedule = .two) ∧
        (x.federallyProhibited ∨ ⟨true,true⟩ ∈ x.states) := by
    simp only [Expense.blocked, legacyClaim, Bool.and_eq_true, Bool.or_eq_true, member,
      local_prohibition, and_assoc]
  by_cases hy : x.paidOrIncurredYear = 2025
  · cases hb : x.inCarryingOnBusiness <;> by_cases hc : Expense.blocked (legacyClaim x) <;>
      simp [claimExpected, claimRun, Expense.denied, hy, hb, ←h, hc] <;> exact ⟨rfl, rfl⟩
  · simp [claimRun, claimExpected, hy]

def claimLaw (x : Claim) (y : Outcome (Nat × Nat)) := y = claimExpected x

theorem claim_agrees (x : Claim) (y : Outcome (Nat × Nat)) :
    claimRun x = y ↔ claimLaw x y := by
  simp only [claim_exact, claimLaw, eq_comm]

def claimSample : Claim := ⟨2025,true,true,.one,true,[⟨true,false⟩],1200000,100000⟩
def expenditure : Rule := rule claimLaw claimRun claim_agrees claimSample

theorem matched_state_required :
    let noFederalBan := { claimSample with federallyProhibited := false }
    expenditure.run claimSample = .special (1200000,100000) ∧
    expenditure.run { noFederalBan with states := [⟨false,true⟩,⟨true,false⟩] } = .ordinary (0,0) ∧
    expenditure.run { noFederalBan with schedule := .two, states := [⟨true,true⟩] } =
      .special (1200000,100000) ∧
    expenditure.run { claimSample with schedule := .other } = .ordinary (0,0) ∧
    expenditure.run { claimSample with paidOrIncurredYear := 2024 } = .outside := ⟨rfl, rfl, rfl, rfl, rfl⟩

end TaxLaw.CheckFederalReceipts
