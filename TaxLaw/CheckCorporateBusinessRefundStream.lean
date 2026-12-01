import TaxLaw.CheckCorporateAnnualBusinessElection

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

namespace CapElection

structure Payment where
  conversion : Conversion
  annualFifthsOfCent : Nat
  againstTaxFifths : Nat
  againstOtherAmountsFifths : Nat
  fromTaxReliefAndRefundAccountFifths : Nat
  assignable : Bool
  adjustmentTreatedAsMathError : Bool
  mayAssessUnder19051Cents : Nat
  deriving Repr, ToJson, DecidableEq

/-- In fifths of a cent, an exact 20% installment needs no intermediate rounding. -/
def installment (x : Request) (c : Conversion) :=
  if x.sameMemberClaiming && 3 ≤ x.periodsAfterElection && x.periodsAfterElection < 8
  then c.memberConvertedCents else 0

def distribute (x : Request) (c : Conversion) : Payment :=
  let n := installment x c
  let tax := min n (5*x.taxRemainingCents)
  let other := min (n-tax) (5*x.otherAmountsDueCents)
  let reported := x.annualCreditClaimedInFifthsOfCent.getD n
  ⟨c,n,tax,other,n-tax-other,false,n != reported,
    if reported > n then x.taxSeparatelyFoundDueOnDisallowanceCents else 0⟩

def Priorities (x : Request) (c : Conversion) (v : Payment) :=
  let inTerm := x.sameMemberClaiming ∧ x.periodsAfterElection ∈ [3,4,5,6,7]
  v.conversion = c ∧ ¬v.assignable ∧
  (inTerm → v.annualFifthsOfCent = c.memberConvertedCents) ∧
  (¬inTerm → v.annualFifthsOfCent = 0) ∧
  v.annualFifthsOfCent = v.againstTaxFifths + v.againstOtherAmountsFifths +
    v.fromTaxReliefAndRefundAccountFifths ∧
  v.againstTaxFifths ≤ 5*x.taxRemainingCents ∧
  v.againstOtherAmountsFifths ≤ 5*x.otherAmountsDueCents ∧
  (v.annualFifthsOfCent > v.againstTaxFifths → v.againstTaxFifths = 5*x.taxRemainingCents) ∧
  (v.fromTaxReliefAndRefundAccountFifths > 0 → v.againstOtherAmountsFifths = 5*x.otherAmountsDueCents) ∧
  (v.adjustmentTreatedAsMathError ↔
    ∃ k, x.annualCreditClaimedInFifthsOfCent = some k ∧ k ≠ v.annualFifthsOfCent) ∧
  v.mayAssessUnder19051Cents =
    if x.annualCreditClaimedInFifthsOfCent.getD 0 > v.annualFifthsOfCent
    then x.taxSeparatelyFoundDueOnDisallowanceCents else 0

theorem five_periods (x : Request) (c : Conversion) (n : Nat) :
    installment x c = n ↔
    ((x.sameMemberClaiming ∧ x.periodsAfterElection ∈ [3,4,5,6,7]) → n = c.memberConvertedCents) ∧
    (¬(x.sameMemberClaiming ∧ x.periodsAfterElection ∈ [3,4,5,6,7]) → n = 0) := by
  simp [installment]
  grind

theorem prior_obligations (x : Request) (c : Conversion) (v : Payment) :
    distribute x c = v ↔ Priorities x c v := by
  have window := (five_periods x c _).mp rfl
  have n (h : Priorities x c v) := (five_periods x c v.annualFifthsOfCent).mpr
    ⟨h.2.2.1,h.2.2.2.1⟩
  constructor
  · intro e
    subst v
    cases reported : x.annualCreditClaimedInFifthsOfCent <;>
      simp [Priorities,distribute,reported] at * <;> grind
  · intro h
    have annual := n h
    cases v
    cases reported : x.annualCreditClaimedInFifthsOfCent <;>
      simp [Priorities,distribute,reported] at * <;> grind

def calculate (co : Bool) (x : Request) : Payment :=
  let amount := CreditCeiling.breakdown .budget2024 co
  distribute x (convert x (amount x.asFirstFiled) (amount (currentClaims x)))

def Calculated (co : Bool) (x : Request) (v : Payment) :=
  ∃ first now c, CreditCeiling.Accounting .budget2024 co x.asFirstFiled first ∧
    CreditCeiling.Accounting .budget2024 co (currentClaims x) now ∧
    AllOrNone x first now c ∧ Priorities x c v

theorem corrected_lot (co : Bool) (x : Request) (v : Payment) :
    calculate co x = v ↔ Calculated co x v := by
  simp [Calculated,calculate,←CreditCeiling.at_each_turn,←group_and_owners,←prior_obligations]

def recordsNeeded := "核实原申报和调整后同一年度、合并组及各成员的抵免额与合法使用次序"

def refund (co : Bool) (x : Request) : Outcome Payment :=
  if CreditCeiling.forYear .budget2024 x.asFirstFiled.yearBegan then
    requireFacts (consistent co x) recordsNeeded (.ordinary (calculate co x))
  else .outside

def Refunded (co : Bool) (x : Request) (y : Outcome Payment) :=
  let electionPeriod := CreditCeiling.RelevantHistory .budget2024 x.asFirstFiled.yearBegan
  (electionPeriod ∧ Supported (SameCohort co x) recordsNeeded
    (∃ v, y = .ordinary v ∧ Calculated co x v) y) ∨
  (¬electionPeriod ∧ y = .outside)

theorem origin_controls (co : Bool) (x : Request) (y : Outcome Payment) :
    refund co x = y ↔ Refunded co x y := by
  simp [refund,Refunded,Supported,requireFacts,←CreditCeiling.in_window,←after_adjustment,←corrected_lot]
  grind

inductive Question where
  | claim (facts : Request)
  | administration (action : ConstructionLaw.Rulemaking)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | payment (amount : Payment)
  | authorityAndException (powers : Bool × Bool)
  deriving Repr, ToJson, DecidableEq

def election (co : Bool) : Question → Outcome Reply
  | .claim x => identified .payment (refund co x)
  | .administration a => identified .authorityAndException ((CreditCeiling.board true).run a)

def Election (co : Bool) : Question → Outcome Reply → Prop
  | .claim x, y => Assigned .payment (Refunded co x) y
  | .administration a, y => Assigned .authorityAndException ((CreditCeiling.board true).law a) y

theorem returned_rights (co : Bool) (x : Question) (y : Outcome Reply) :
    election co x = y ↔ Election co x y := by
  cases x with
  | claim x => exact assigned (origin_controls co x) Reply.payment y
  | administration a => exact assigned ((CreditCeiling.board true).agrees a) Reply.authorityAndException y

def election2025 (co : Bool) (x : Question) :=
  identified (CreditCeiling.under2024 .refundElection co) (election co x)

theorem elected_under_sb175 (co : Bool) (x : Question) (y : Outcome (Enactment Reply)) :
    election2025 co x = y ↔ CreditCeiling.Predecessor .refundElection co (Election co x) y :=
  CreditCeiling.applicable_edition .refundElection co (returned_rights co x) y

def filed : Filed :=
  ⟨true,20260415,20261015,true,false,90000000,[none,some 90000000]⟩

def exampleGroup : Request :=
  ⟨CreditCeiling.combinedExample true 2025,some filed,none,1,3,true,5000000,1000000,none,0⟩

def exampleIndividual : Request :=
  {exampleGroup with
    asFirstFiled := CreditCeiling.oneCredit false 2025, member := 0,
    filedElection := some {filed with aggregateElectedCents := 50000000,attachmentsByMember := []}}

def annual (co : Bool) := rule
  (fun x => CreditCeiling.Predecessor .refundElection co (Election co x))
  (election2025 co) (elected_under_sb175 co) (.claim (if co then exampleGroup else exampleIndividual))

theorem original_members_only :
    (calculate true exampleGroup).fromTaxReliefAndRefundAccountFifths = 60000000 ∧
    (calculate true {exampleGroup with periodsAfterElection := 2}).annualFifthsOfCent = 0 ∧
    (calculate true {exampleGroup with periodsAfterElection := 7}).annualFifthsOfCent = 90000000 ∧
    (calculate true {exampleGroup with periodsAfterElection := 8}).annualFifthsOfCent = 0 ∧
    (calculate true {exampleGroup with sameMemberClaiming := false}).annualFifthsOfCent = 0 ∧
    (calculate true {exampleGroup with filedElection := some {filed with attachmentsByMember := []}}).conversion.memberNonconvertedCarryCents = 90000000 := by decide +kernel

theorem amended_return_does_not_cancel_choice :
    let correction := {exampleIndividual.asFirstFiled with orderedCredits :=
      [{CreditCeiling.personalResearch with creditCapacityIgnoringThisLimitCents := 520000001}]}
    let v := calculate false {exampleIndividual with
      redetermined := some (.audit,correction),
      annualCreditClaimedInFifthsOfCent := some 50000000, taxSeparatelyFoundDueOnDisallowanceCents := 1000000}
    v.conversion.irrevocable ∧ v.adjustmentTreatedAsMathError ∧
      v.annualFifthsOfCent = 20000001 ∧ v.mayAssessUnder19051Cents = 1000000 := by decide +kernel

end CapElection
end TaxLaw.CheckCorporate
