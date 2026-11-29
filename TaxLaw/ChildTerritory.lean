import TaxLaw.ChildAdvances
namespace TaxLaw.FilingCredit
open Lean
open TaxCode.Individual

-- §24(d)(2). Amounts for the applicable calendar/taxable year,
-- assessed taxes and equivalent payments entered once. Return twice
-- the eligible amount to retain a half-cent or half-dollar exactly.
structure Taxes where
  employee3101 : Nat
  railroad3201a : Nat
  equivalent3121l : Nat
  selfEmployment1401 : Nat
  representative3211a : Nat
  refund6413c : Nat
  deriving FromJson, ToJson, Repr

def grossTwice (w : Taxes) :=
  2*(w.employee3101+w.railroad3201a+w.equivalent3121l)+w.selfEmployment1401+w.representative3211a
def socialTwice (w : Taxes) := grossTwice w - 2*w.refund6413c

theorem social_security_base (w : Taxes) (ok : 2*w.refund6413c ≤ grossTwice w) :
    socialTwice w + 2*w.refund6413c =
      2*w.employee3101+2*w.railroad3201a+2*w.equivalent3121l+
      w.selfEmployment1401+w.representative3211a := by
  unfold socialTwice grossTwice at *; omega

inductive Possession where
  | none
  | mirror (residentTaxDeterminedAsIfUSUnderUSIncomeTaxLaw creditAllowable : Bool)
      (lossSecretaryDeterminesFromGovernmentInformation : Nat)
  | puertoRico (bonaFide937a : Bool)
  | americanSamoa (approvedPromptDistributionPlan eligibleForDistribution bonaFide937a : Bool)
      (secretaryEstimateDisregardingPuertoRicoRules : Nat)
  deriving DecidableEq, FromJson, ToJson, Repr

inductive Route where
  | ordinary | noFederal24 | withoutThreeChildMinimum | similarRuleForSamoa | review
  deriving Repr, DecidableEq, ToJson

structure Routing where
  individual : Route
  transferToGovernmentUnder1324b2 : Option Nat
  deriving Repr, DecidableEq, ToJson

-- Tax years after 2021. The revived §24(i)(1) is now an indexing
-- provision. Do not infer privileges from the legacy cross-reference.
def route : Possession → Routing
  | .none => ⟨.ordinary,none⟩
  | .mirror true credit loss => ⟨if credit then .noFederal24 else .ordinary, some loss⟩
  | .mirror false _ _ => ⟨.review,none⟩
  | .puertoRico bona => ⟨if bona then .withoutThreeChildMinimum else .ordinary,none⟩
  | .americanSamoa true eligible _ estimate =>
    ⟨if eligible then .noFederal24 else .ordinary, some estimate⟩
  | .americanSamoa false _ bona _ => ⟨if bona then .similarRuleForSamoa else .ordinary,none⟩

theorem mirror_coordination (yes : Bool) (loss : Nat) :
    (route (.mirror true yes loss)).transferToGovernmentUnder1324b2 = some loss ∧
    ((route (.mirror true yes loss)).individual = .noFederal24 ↔ yes = true) := by
  cases yes <;> simp [route]

theorem plan_and_sovereign (plan eligible bona : Bool) (amount : Nat) :
    let x := route (.americanSamoa plan eligible bona amount)
    (x.transferToGovernmentUnder1324b2 = some amount ↔ plan) ∧
    (x.individual = .noFederal24 ↔ plan ∧ eligible) ∧
    (x.individual = .similarRuleForSamoa ↔ ¬plan ∧ bona) := by
  cases plan <;> cases eligible <;> cases bona <;> simp [route]

-- A §24-only computation for 2025. Tax left is determined AFTER
-- all prior uses under §26. No interfering credit, foreign filing
-- or allocation inference. Amounts are in whole dollars.
structure Calculation where
  filing : Filing
  period : Period
  possession : Possession
  barredChild : Bool
  kidsCounted8812 : Nat
  othersCounted8812 : Nat
  agi : Int
  excluded911 : Nat
  excluded931 : Nat
  excluded933 : Nat
  elects911 : Bool
  taxRoom : Nat
  earned8812 : Int
  taxes : Taxes
  eitcAllowed : Nat
  deriving FromJson, ToJson, Repr

def magi24 (q : Calculation) := q.agi + q.excluded911 + q.excluded931 + q.excluded933

structure ChildLines where
  afterPhaseout : Int
  nonrefundable : Int
  refundableUnderChildOnlyCap : Int
  refundableUnderCombinedUnusedCap : Int
  payrollAlternativeAvailable : Bool
  deriving Repr, DecidableEq, ToJson

def noChild : ChildLines := ⟨0,0,0,0,false⟩
def childLines (q : Calculation) (territorial : Bool) : ChildLines :=
  let c := D.CtcCounts.mk q.kidsCounted8812 q.othersCounted8812
  let m := magi24 q
  let f := q.filing
  let full := D.ctcAfterPhaseout f m c
  let used := D.ctcNonrefundable f m c q.taxRoom
  let alternative := territorial || c.children ≥ 3
  let rateAmount := D.pctRound (D.pos (q.earned8812-D.actcEarnedFloor)) D.actcRateBp
  let ss := roundDollar (socialTwice q.taxes) 2
  let potential := max rateAmount (if alternative then D.pos (ss-q.eitcAllowed) else 0)
  let unused := min potential (full-used)
  ⟨full,used,if q.elects911 then 0 else min (D.actcCapA f m c) unused,
    if q.elects911 then 0 else min (D.actcPerChildCap*c.children) unused,
    alternative && !q.elects911⟩

def childTax (q : Calculation) : Except String ChildLines := do
  if q.barredChild || q.period == .otherShort then return noChild
  if (!q.elects911 && q.excluded911 != 0) || 2*q.taxes.refund6413c > grossTwice q.taxes then
    throw "Reconcile 911 exclusion and payroll refunds"
  match (route q.possession).individual with
  | .noFederal24 => return noChild
  | .review | .similarRuleForSamoa => throw "Determine possession law and treatment under §24(k)"
  | .ordinary => return childLines q false
  | .withoutThreeChildMinimum => return childLines q true

theorem period_exception (q : Calculation) :
    childTax {q with period := .otherShort} = .ok noChild ∧
    childTax {q with period := .closedOnDeath} = childTax {q with period := .full} := by
  constructor
  · simp [childTax]; rfl
  · rfl

theorem domestic_agreement (q : Calculation) :
    let y := childLines q false
    let c := D.CtcCounts.mk q.kidsCounted8812 q.othersCounted8812
    let ss := roundDollar (socialTwice q.taxes) 2
    y.refundableUnderChildOnlyCap =
      D.actcStatute q.filing (magi24 q) c q.taxRoom q.earned8812 ss q.eitcAllowed q.elects911 ∧
    y.refundableUnderCombinedUnusedCap =
      if q.elects911 then 0 else D.actcForm q.filing (magi24 q) c q.taxRoom q.earned8812 ss q.eitcAllowed := by
  simp [childLines,D.actcStatute,D.actcForm,D.actcEarnedAmount]
  split <;> omega

theorem annual_24 (q : Calculation) (territorial : Bool) :
    (childLines q territorial).afterPhaseout =
      max 0 (2200*(q.kidsCounted8812:Int) + 500*q.othersCounted8812 -
        50 * ((max 0 (q.agi+q.excluded911+q.excluded931+q.excluded933 -
          (if q.filing == .mfj then 400000 else 200000)) + 999) / 1000)) := by
  unfold childLines D.ctcAfterPhaseout D.ctcTentative D.ctcReduction magi24
  cases q.filing <;>
    simp [D.ceilDiv,D.ctcThreshold,D.ctcPerChild,D.odcPerDependent,D.pos] <;> omega

def territory (place : Possession) : Calculation :=
  ⟨.single,.full,place,false,1,0,0,0,0,12000,false,0,0,⟨918,0,0,0,0,0⟩,0⟩

theorem puerto_rico_one_child :
    (childTax (territory (.puertoRico true))).toOption = some ⟨2200,0,918,918,true⟩ ∧
      (childTax (territory .none)).toOption = some ⟨2200,0,0,0,false⟩ := by decide +kernel
end TaxLaw.FilingCredit
