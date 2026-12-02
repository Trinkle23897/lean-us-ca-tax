import TaxLaw.CheckFederalReceipts

namespace TaxLaw.IndependentGiftExpenses

open StatutoryCheck CheckFederalReceipts

/-- One pass over disjoint, already attributed amounts. The triple records
    property, income belonging to the recipient, and income taxed to the donor. -/
def divide : Part → Nat × Nat × Nat
  | .property v => (v, 0, 0)
  | .subsequentIncome i | .incomeRight i | .beneficiaryIncomeJ i => (0, i, 0)
  | .installments p i => (p, i, 0)
  | .specifiedOtherwiseIncome v k limitedToIncome =>
      if k ≤ 3 ∧ !limitedToIncome then (v, 0, 0) else (0, v, 0)
  | .taxedToGrantorOrAssignor v => (0, 0, v)

def amounts : List Part → Nat × Nat × Nat
  | [] => (0, 0, 0)
  | head :: tail =>
    let a := divide head
    let b := amounts tail
    (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

def predictGift (x : CheckFederalReceipts.Receipt) : Outcome GiftResult :=
  let (value, earnings, otherTaxpayer) := amounts x.parts
  if x.toOrForEmployee && x.byOrForEmployer then
    .special ⟨0, value + earnings, otherTaxpayer, ["US:74/c", "US:132/e"]⟩
  else match x.acquisition with
    | .other => .outside
    | .unresolved => .needs "Character of receipt, including the transferor's predominant motive"
    | .gift | .inheritance | .bequest | .devise => .ordinary ⟨value, earnings, otherTaxpayer, []⟩

theorem property_and_income (ps : List Part) :
    amounts ps = ((ps.map principal).sum, (ps.map incomePart).sum, (ps.map attributedElsewhere).sum) := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    have parts : divide p = (principal p, incomePart p, attributedElsewhere p) := by
      cases p with
      | specifiedOtherwiseIncome v k onlyIncome =>
        cases onlyIncome <;> by_cases h : 3 < k <;>
          simp [divide, principal, incomePart, attributedElsewhere, h, ← Nat.not_lt]
      | _ => rfl
    simp [amounts, parts, ih]

theorem gift_agrees (x : CheckFederalReceipts.Receipt) : gift.run x = predictGift x := by
  change giftRun x = _
  rw [gift_exact]
  cases x with
  | mk a b c ps =>
    cases a <;> cases b <;> cases c <;>
      simp [giftExpected, predictGift, property_and_income, needOrigin]

theorem prior_exclusion (x : CheckFederalReceipts.Receipt)
    (known : (legacyGift x).giftBequestDeviseOrInheritance = true) :
    HealthPay.gift.rule.run ⟨some true, legacyGift x⟩ =
      SourceReading.Decision.effect
        (if x.byOrForEmployer && x.toOrForEmployee then 0 else (amounts x.parts).1) := by
  have cap : (legacyGift x).incomePortionIncludingSubchapterJ ≤ (legacyGift x).totalValue := by
    simp [legacyGift, split_receipts]
  change SourceReading.applyWhen (⟨some true, legacyGift x⟩ : SourceReading.Subject _)
    ((legacyGift x).giftBequestDeviseOrInheritance &&
       (legacyGift x).incomePortionIncludingSubchapterJ ≤ (legacyGift x).totalValue)
    (HealthPay.giftPart (legacyGift x)) = _
  simp only [known, cap, decide_true, Bool.true_and]
  simp [SourceReading.applyWhen, legacyGift, HealthPay.giftPart, property_and_income, split_receipts]

theorem one_income_one_attribution :
    giftRun ⟨.inheritance, false, false, [.property 1000000, .subsequentIncome 20000]⟩ =
      .ordinary ⟨1000000, 20000, 0, []⟩ ∧
    giftRun ⟨.devise, false, false, [.incomeRight 20000]⟩ = .ordinary ⟨0, 20000, 0, []⟩ ∧
    giftRun ⟨.bequest, false, false, [.property 800000, .beneficiaryIncomeJ 200000]⟩ =
      giftRun ⟨.bequest, false, false, [.installments 800000 200000]⟩ ∧
    giftRun ⟨.bequest, false, false, [.property 800000, .specifiedOtherwiseIncome 200000 4 false]⟩ =
      .ordinary ⟨800000, 200000, 0, []⟩ := by decide +kernel

/-- There must be at least one prohibition of this trade by a jurisdiction in
    which it operates. An independent business has its own claim. -/
def predictExpense (x : CheckFederalReceipts.Claim) : Outcome (Nat × Nat) :=
  if x.paidOrIncurredYear == 2025 && x.inCarryingOnBusiness then
    let noStateBan := x.states.all (fun s => !s.businessConductedHere || !s.sameTradeProhibited)
    if x.schedule == .other || !x.businessOrItsActivitiesConstituteTrafficking ||
        (noStateBan && !x.federallyProhibited) then .ordinary (0, 0)
    else .special (x.deductionCents, x.creditCents)
  else .outside

theorem no_state_ban (ss : List StateLaw) :
    ss.all (fun s => !s.businessConductedHere || !s.sameTradeProhibited) =
      !ss.any (fun s => s.businessConductedHere && s.sameTradeProhibited) := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp [ih, Bool.not_or, Bool.not_and]

theorem expense_agrees (x : CheckFederalReceipts.Claim) : expenditure.run x = predictExpense x := by
  change claimRun x = _
  unfold predictExpense
  rw [no_state_ban]
  simp only [claimRun, legacyClaim, Expense.denied, Expense.blocked]
  grind

theorem prior_refusal (x : CheckFederalReceipts.Claim) (year : x.paidOrIncurredYear = 2025)
    (operating : x.inCarryingOnBusiness = true) :
    Expense.refusal.rule.run ⟨some true, legacyClaim x⟩ =
      match predictExpense x with
      | .special denied => SourceReading.Decision.effect denied
      | _ => SourceReading.Decision.outside := by
  rw [←expense_agrees]
  change SourceReading.applyWhen (⟨some true, legacyClaim x⟩ : SourceReading.Subject _)
    (Expense.blocked (legacyClaim x)) (Expense.denied false (legacyClaim x)) =
      match claimRun x with
      | .special denied => SourceReading.Decision.effect denied
      | _ => SourceReading.Decision.outside
  cases h : Expense.blocked (legacyClaim x) <;>
    simp [SourceReading.applyWhen, SourceReading.unavailable, claimRun, h, year, operating]

theorem separate_business :
    let x := {claimSample with deductionCents := 500000, creditCents := 0}
    claimRun x = .special (500000, 0) ∧
    claimRun {x with businessOrItsActivitiesConstituteTrafficking := false} = .ordinary (0, 0) ∧
    claimRun {x with inCarryingOnBusiness := false} = .outside := by decide +kernel

end TaxLaw.IndependentGiftExpenses
