import TaxLaw.CheckCaliforniaPropertyCalendar

namespace TaxLaw.CheckCalifornia
open Lean StatutoryCheck

/-- One valuation, or one special-assessment entry without a value. -/
structure CostEntry where
  roll : Roll
  onSecuredRoll : Bool
  classified : PropertyClass
  separatelyValued : Bool
  specialAssessmentWithoutValue : Bool
  unpaidAtSecondDelinquencyCents : Nat
  secondDeadlineDay : Int
  actualNoticeAndRecordCostCents : Nat
  fire : FireProperty
  deriving Repr, ToJson, FromJson

inductive PreparationCost where
  | collectUpToCents (limit : Nat)
  | cancelAndSuspendThrough (day : California.Date)
  deriving Repr, DecidableEq, ToJson

def costRun (alt : Bool) (x : CostEntry) : Outcome PreparationCost :=
  resolveCases (alternative x.roll == alt && x.onSecuredRoll && x.unpaidAtSecondDelinquencyCents > 0 &&
      (x.separatelyValued || x.specialAssessmentWithoutValue) &&
      (realty x.classified || x.classified == .personalCrossSecured))
    (fireCancellation x.fire x.secondDeadlineDay)
    (.collectUpToCents (min x.actualNoticeAndRecordCostCents 5500)) (.cancelAndSuspendThrough ⟨2026,4,10⟩)

def costLaw (alt : Bool) (x : CostEntry) : Outcome PreparationCost → Prop :=
  legalCases (x.classified ∈ [PropertyClass.personalCrossSecured,.possessoryInterest,.realEstate] ∧
      (x.specialAssessmentWithoutValue ∨ x.separatelyValued) ∧ x.unpaidAtSecondDelinquencyCents ≠ 0 ∧
      x.onSecuredRoll ∧ (alt ↔ supervisorsOrdered x.roll))
    (suspendedIn2025 x.fire x.secondDeadlineDay)
    (.collectUpToCents (if x.actualNoticeAndRecordCostCents ≤ 5500 then x.actualNoticeAndRecordCostCents else 5500))
    (.cancelAndSuspendThrough ⟨2026,4,10⟩)

theorem cost_agrees (alt : Bool) (x : CostEntry) (y : Outcome PreparationCost) :
    costRun alt x = y ↔ costLaw alt x y := by
  simp only [costRun,costLaw,Nat.min_def]
  apply cases_agree
  · simp [realty,← alternative_agrees]; grind
  · exact cancellation_agrees _ _

def specialAssessmentExample (alt : Bool) : CostEntry :=
  ⟨{ sampleCounty alt with fiscalYear := .ending2025 },true,.realEstate,false,true,5400,100,6000,
    { fireExample with propertyZIP := 94102 }⟩

def delinquentCost (alt : Bool) : Rule :=
  rule (costLaw alt) (costRun alt) (cost_agrees alt) (specialAssessmentExample alt)

inductive CollectionChapter where
  | ordinary | alternativeInstallments | unsecured
  deriving Repr, DecidableEq, ToJson, FromJson

structure PartialTender where
  roll : Roll
  secured : Bool
  supervisorsApprovedPartialPayment : Bool
  taxDue : Nat
  penaltiesDue : Nat
  interestDue : Nat
  costsDue : Nat
  tendered : Nat
  deriving Repr, ToJson, FromJson

structure PartialPermission where
  ifAcceptedPayChargesFirst : Nat
  thenApplyToTax : Nat
  treatRemainderAsDelinquentTax : Nat
  deriving Repr, DecidableEq, ToJson

def partialRun (ch : CollectionChapter) (x : PartialTender) : Outcome PartialPermission :=
  let which := if !x.secured then .unsecured else
    if alternative x.roll then .alternativeInstallments else CollectionChapter.ordinary
  let charges := x.penaltiesDue + x.interestDue + x.costsDue
  ordinaryWhen (ch == which && x.tendered > 0 && x.tendered < charges + x.taxDue &&
      x.supervisorsApprovedPartialPayment)
    ⟨min x.tendered charges, x.tendered-charges, charges+x.taxDue-x.tendered⟩

def partialLaw (ch : CollectionChapter) (x : PartialTender) : Outcome PartialPermission → Prop :=
  let charges := x.costsDue + x.interestDue + x.penaltiesDue
  effectLaw (x.supervisorsApprovedPartialPayment ∧ x.tendered ≠ 0 ∧ x.tendered < x.taxDue + charges ∧
    match ch with
    | .unsecured => ¬x.secured
    | .ordinary => x.secured ∧ ¬supervisorsOrdered x.roll
    | .alternativeInstallments => x.secured ∧ supervisorsOrdered x.roll) fun d =>
      d.ifAcceptedPayChargesFirst ≤ charges ∧
      (d.thenApplyToTax = 0 ∨ d.ifAcceptedPayChargesFirst = charges) ∧
      d.ifAcceptedPayChargesFirst + d.thenApplyToTax = x.tendered ∧
      d.treatRemainderAsDelinquentTax = x.taxDue + charges - x.tendered

theorem partial_agrees (ch : CollectionChapter) (x : PartialTender) (y : Outcome PartialPermission) :
    partialRun ch x = y ↔ partialLaw ch x y := by
  apply effect_agrees
  · cases ch <;> simp [← alternative_agrees] <;> grind
  · rintro ⟨a,b,c⟩; simp; omega

def partialPayment (ch : CollectionChapter) : Rule :=
  rule (partialLaw ch) (partialRun ch) (partial_agrees ch)
    ⟨sampleCounty (ch == .alternativeInstallments),ch != .unsecured,true,9000,900,320,200,5000⟩

structure PropertyPayment where
  taxDueCents : Nat
  taxPaidCents : Nat
  deriving Repr, ToJson, FromJson

inductive OverpaymentNotice where
  | mailToLastKnownAddress (excessCents : Nat) (mayClaimRefundUnderChapterAt : Nat)
  deriving Repr, DecidableEq, ToJson

def excessRun (x : PropertyPayment) : Outcome OverpaymentNotice :=
  let n := x.taxPaidCents-x.taxDueCents
  ordinaryWhen (n > 2000) (.mailToLastKnownAddress n 5096)

def excessLaw (x : PropertyPayment) (y : Outcome OverpaymentNotice) : Prop :=
  match y with
  | .outside => x.taxPaidCents ≤ x.taxDueCents + 2000
  | .ordinary (.mailToLastKnownAddress n reference) =>
      n + x.taxDueCents = x.taxPaidCents ∧ n > 2000 ∧ reference = 5096
  | _ => False

theorem excess_agrees (x : PropertyPayment) (y : Outcome OverpaymentNotice) :
    excessRun x = y ↔ excessLaw x y := by
  cases y with
  | ordinary e => cases e; simp [excessRun,excessLaw,ordinaryWhen]; grind
  | outside | needs _ | special _ => simp [excessRun,excessLaw,ordinaryWhen] <;> grind

def excess : Rule := rule excessLaw excessRun excess_agrees ⟨21900,23901⟩

structure PropertyOffset where
  refundParcelId : Nat
  delinquentParcelId : Nat
  refundRecipientOrPrincipalId : Nat
  liablePersonOrPrincipalId : Nat
  refundDueCents : Nat
  delinquentTaxDueCents : Nat
  deriving Repr, ToJson, FromJson

def propertyOffsetRun (x : PropertyOffset) : Outcome Nat :=
  ordinaryWhen (x.refundParcelId == x.delinquentParcelId &&
    x.refundRecipientOrPrincipalId == x.liablePersonOrPrincipalId &&
    x.refundDueCents > 0 && x.delinquentTaxDueCents > 0)
    (min x.refundDueCents x.delinquentTaxDueCents)

def propertyOffsetLaw (x : PropertyOffset) : Outcome Nat → Prop :=
  effectLaw (x.delinquentTaxDueCents ≠ 0 ∧ x.refundDueCents ≠ 0 ∧
    x.liablePersonOrPrincipalId = x.refundRecipientOrPrincipalId ∧ x.delinquentParcelId = x.refundParcelId)
    fun permittedMaximum => permittedMaximum ≤ x.refundDueCents ∧ permittedMaximum ≤ x.delinquentTaxDueCents ∧
      (permittedMaximum = x.refundDueCents ∨ permittedMaximum = x.delinquentTaxDueCents)

theorem propertyOffset_agrees (x : PropertyOffset) (y : Outcome Nat) :
    propertyOffsetRun x = y ↔ propertyOffsetLaw x y := by
  apply effect_agrees
  · simp; omega
  · intro n; omega

def propertyOffset : Rule := rule propertyOffsetLaw propertyOffsetRun propertyOffset_agrees ⟨5,5,2,2,1200,1700⟩

theorem actual_cost_ceiling_and_no_cross_parcel_credit :
    costRun true (specialAssessmentExample true) = .ordinary (.collectUpToCents 5500) ∧
    costRun false {specialAssessmentExample false with actualNoticeAndRecordCostCents := 1000} =
      .ordinary (.collectUpToCents 1000) ∧
    excessRun ⟨21900,23900⟩ = .outside ∧
    propertyOffsetRun ⟨5,4,2,2,1700,1700⟩ = .outside ∧
    partialRun .unsecured ⟨sampleCounty false,false,true,1000,50,20,30,65⟩ = .ordinary ⟨65,0,1035⟩ := by decide +kernel

end TaxLaw.CheckCalifornia
