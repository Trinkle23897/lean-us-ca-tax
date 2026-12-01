import TaxLaw.CheckCaliforniaAgency

namespace TaxLaw.CheckCalifornia
open Lean StatutoryCheck

/-- Month counts are aggregate California presence over the taxable year.
    The presumption alone does not decide residence under §17014. -/
structure Presence where
  wholeMonthsInState : Nat
  positiveRemainingFraction : Bool
  adjudicatorAcceptedTemporaryOrTransitoryEvidence : Bool
  deriving Repr, ToJson, FromJson

inductive Presumption where
  | presumedResident | presumptionOvercome
  deriving Repr, DecidableEq, ToJson

def residenceRun (x : Presence) : Outcome Presumption :=
  if x.wholeMonthsInState > 12 || (x.wholeMonthsInState == 12 && x.positiveRemainingFraction) then
    .needs "Aggregate California months in one taxable year"
  else resolveCases (x.wholeMonthsInState > 9 ||
    (x.positiveRemainingFraction && x.wholeMonthsInState == 9))
    x.adjudicatorAcceptedTemporaryOrTransitoryEvidence .presumedResident .presumptionOvercome

def residenceLaw (x : Presence) (y : Outcome Presumption) : Prop :=
  let roundedUp := x.wholeMonthsInState + (if x.positiveRemainingFraction then 1 else 0)
  (roundedUp > 12 ∧ y = .needs "Aggregate California months in one taxable year") ∨
  (roundedUp ≤ 12 ∧ legalCases (roundedUp > 9)
    x.adjudicatorAcceptedTemporaryOrTransitoryEvidence .presumedResident .presumptionOvercome y)

theorem residence_agrees (x : Presence) (y : Outcome Presumption) :
    residenceRun x = y ↔ residenceLaw x y := by
  cases y <;> simp [residenceRun,residenceLaw,legalCases,resolveCases] <;> grind

def residence : Rule := rule residenceLaw residenceRun residence_agrees ⟨9,true,false⟩

/-- One dated balance, before estimated tax payments and §19002 credits.
    Previously assessed deficiencies exclude the separate unassessed receipts. -/
structure DeficiencyRecord where
  taxImposedBeforePrepayments : Nat
  lastOriginalOrAmendedTaxBeforePrepayments : Option Nat
  priorDeficienciesAssessed : Nat
  priorDeficienciesCollectedWithoutAssessment : Nat
  deriving Repr, ToJson, FromJson

def previouslyDisclosed (r : DeficiencyRecord) :=
  r.lastOriginalOrAmendedTaxBeforePrepayments.getD 0 +
    r.priorDeficienciesAssessed + r.priorDeficienciesCollectedWithoutAssessment

inductive Repayment where
  | abatement | credit | refund | otherRepayment
  deriving Repr, ToJson, FromJson

/-- Separate components of a mixed-ground payment. Only the portion
    actually granted on redetermination of the tax enters the test. -/
structure RepaymentItem where
  kind : Repayment
  recordAtRepayment : DeficiencyRecord
  amountOnGroundOfTaxRedetermination : Nat
  deriving Repr, ToJson, FromJson

def rebates : Nat → List RepaymentItem → Nat
  | prior, [] => prior
  | prior, event :: events =>
    let r := event.recordAtRepayment
    let amount := if r.taxImposedBeforePrepayments < previouslyDisclosed r - prior then
      event.amountOnGroundOfTaxRedetermination else 0
    rebates (prior + amount) events

/-- The statutory comparison at each event sees only earlier rebates. -/
def rebateRecord : List RepaymentItem → Nat → Nat → Prop
  | [], earlier, final => final = earlier
  | e :: rest, earlier, final =>
    let r := e.recordAtRepayment
    let comparison := r.taxImposedBeforePrepayments + earlier <
       r.priorDeficienciesAssessed + r.priorDeficienciesCollectedWithoutAssessment +
       r.lastOriginalOrAmendedTaxBeforePrepayments.getD 0
    (comparison ∧ rebateRecord rest (earlier+e.amountOnGroundOfTaxRedetermination) final) ∨
    (¬comparison ∧ rebateRecord rest earlier final)

theorem rebates_agree (items : List RepaymentItem) (earlier total : Nat) :
    rebates earlier items = total ↔ rebateRecord items earlier total := by
  induction items generalizing earlier with
  | nil => exact eq_comm
  | cons e rest ih =>
    simp only [rebates,rebateRecord,previouslyDisclosed,← ih]
    grind

structure TaxBalance where
  part : RTCPart
  current : DeficiencyRecord
  repaymentsOldestFirst : List RepaymentItem
  deriving Repr, ToJson, FromJson

structure NetDeficiency where
  rebatesCents : Nat
  deficiencyCents : Nat
  deriving Repr, DecidableEq, ToJson

def deficiencyRun (x : TaxBalance) : Outcome NetDeficiency :=
  let r := rebates 0 x.repaymentsOldestFirst
  ordinaryWhen (x.part == .pit || x.part == .corporation)
    ⟨r,x.current.taxImposedBeforePrepayments + r - previouslyDisclosed x.current⟩

def deficiencyLaw (x : TaxBalance) : Outcome NetDeficiency → Prop :=
  effectLaw (x.part = .pit ∨ x.part = .corporation) fun y =>
    rebateRecord x.repaymentsOldestFirst 0 y.rebatesCents ∧
    (y.deficiencyCents : Int) =
      max 0 (x.current.taxImposedBeforePrepayments -
        ((x.current.lastOriginalOrAmendedTaxBeforePrepayments.getD 0 : Int) +
          x.current.priorDeficienciesAssessed + x.current.priorDeficienciesCollectedWithoutAssessment -
          y.rebatesCents))

theorem deficiency_agrees (x : TaxBalance) (y : Outcome NetDeficiency) :
    deficiencyRun x = y ↔ deficiencyLaw x y := by
  apply effect_agrees
  · simp
  · rintro ⟨r,d⟩
    simp only [NetDeficiency.mk.injEq,previouslyDisclosed,← rebates_agree]
    omega

def mixedRebates : TaxBalance :=
  let first : DeficiencyRecord := ⟨7300,some 8000,100,200⟩
  ⟨.pit,{first with taxImposedBeforePrepayments := 8700},
    [⟨.refund,first,1000⟩,⟨.credit,first,200⟩]⟩

def deficiency : Rule := rule deficiencyLaw deficiencyRun deficiency_agrees mixedRebates

theorem no_second_rebate_on_unchanged_tax :
    deficiencyRun mixedRebates = .ordinary ⟨1000,1400⟩ ∧
    deficiencyRun ⟨.corporation,⟨500,none,100,200⟩,[]⟩ = .ordinary ⟨0,200⟩ ∧
    residenceRun ⟨9,false,false⟩ = .outside ∧
    residenceRun ⟨9,true,true⟩ = .special .presumptionOvercome := by decide +kernel

end TaxLaw.CheckCalifornia
