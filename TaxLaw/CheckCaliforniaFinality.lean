import TaxLaw.CheckCaliforniaRedetermination

namespace TaxLaw.CheckCalifornia
open Lean StatutoryCheck

structure PetitionOrder where
  account : Account
  orderOrDecisionOnRedetermination : Bool
  insuranceDeficiencyAssessment : Bool
  addressedToPetitioner : Bool
  recipient : NoticeParty
  /-- For this calculation use signed calendar days as the unit of time. -/
  notice : NoticeDocument
  deriving Repr, ToJson, FromJson

def petitionOrder (p : Account) (x : PetitionOrder) : Bool :=
  p == x.account && x.orderOrDecisionOnRedetermination &&
    (p != .insurance || x.insuranceDeficiencyAssessment)

def orderRecipient (p : Account) (x : PetitionOrder) : Bool :=
  x.addressedToPetitioner &&
    (p != .insurance || x.recipient == .insurer || x.recipient == .surplusLineBroker) &&
    (p != .motorFuel || x.recipient == .fuelSupplier) &&
    (p != .diesel || x.notice.addressedToPartyAtRecordedAddress)

def orderService (p : Account) (x : PetitionOrder) (day : Int) : Prop :=
  completedAt p x.notice day ∧ x.addressedToPetitioner ∧
    (p = .diesel → x.notice.addressedToPartyAtRecordedAddress) ∧
    (p = .motorFuel → x.recipient = .fuelSupplier) ∧
    (p = .insurance → x.recipient ∈ [NoticeParty.insurer,.surplusLineBroker])

def orderDay (p : Account) (x : PetitionOrder) :=
  if orderRecipient p x then methodTime p x.notice else none

theorem orderDay_agrees (p : Account) (x : PetitionOrder) (day : Int) :
    orderDay p x = some day ↔ orderService p x day := by
  simp [orderDay,orderRecipient,orderService,← methodTime_agrees]; grind

structure OrderEffect where
  statutoryFinalityDay : Int
  thisSectionMakesResultingAssessmentPayableThen : Bool
  deriving Repr, DecidableEq, ToJson

def orderRun (p : Account) (x : PetitionOrder) : Outcome OrderEffect :=
  if !petitionOrder p x then .outside
  else match orderDay p x with
  | none => .needs "Effective service of the order or decision on the proper recipient"
  | some day => .ordinary ⟨day+30,p == .insurance⟩

def orderLaw (p : Account) (x : PetitionOrder) (y : Outcome OrderEffect) : Prop :=
  let here := x.orderOrDecisionOnRedetermination ∧ x.account = p ∧
      (p = .insurance → x.insuranceDeficiencyAssessment)
  match y with
  | .outside => ¬here
  | .needs q => here ∧ (∀ d, ¬orderService p x d) ∧
      q = "Effective service of the order or decision on the proper recipient"
  | .ordinary a => here ∧ orderService p x (a.statutoryFinalityDay-30) ∧
      (a.thisSectionMakesResultingAssessmentPayableThen ↔ p = .insurance)
  | .special _ => False

theorem order_agrees (p : Account) (x : PetitionOrder) (y : Outcome OrderEffect) :
    orderRun p x = y ↔ orderLaw p x y := by
  cases h : orderDay p x <;> cases y with
  | ordinary d => cases d; simp [orderRun,orderLaw,← orderDay_agrees,h,petitionOrder]; grind
  | outside | needs _ | special _ => simp [orderRun,orderLaw,← orderDay_agrees,h,petitionOrder] <;> grind

def order (p : Account) : Rule :=
  rule (orderLaw p) (orderRun p) (order_agrees p)
    ⟨p,true,p == .insurance,true,(petitionRequest p).role,⟨true,true,.mail 100 .namedPostFacility true⟩⟩

structure FinalPayment where
  account : Account
  source : AssessmentSource
  finalDay : Int
  consecutiveHolidaysStartingOnFinalDay : Nat
  /-- Amount of the tax/fee component, excluding interest and penalties. -/
  principalCents : Nat
  paidOrCreditedToPrincipal : List (Int × Nat)
  asOfEndOfDay : Int
  deriving Repr, ToJson, FromJson

inductive NoticeRemittance where
  | noAdditionalDirectionHere
  | agencyFurnishesCopyFileWithAgencyPayController
  | agencyFurnishesCopyFileWithAgencyPayAgency
  deriving Repr, DecidableEq, ToJson

structure FinalCharges where
  determinationDueInFullOnFinalityDay : Int
  lastTimelyPaymentDay : Int
  addedPenaltyTenthsOfCent : Nat
  remittanceAndCopy : NoticeRemittance
  deriving Repr, DecidableEq, ToJson

def paidThrough (d : Int) (entries : List (Int × Nat)) : Nat :=
  ((entries.filter (fun e => e.1 ≤ d)).map Prod.snd).sum

def paymentLedger (d : Int) : List (Int × Nat) → Nat → Prop
  | [], n => n = 0
  | e :: es, n =>
    (d < e.1 ∧ paymentLedger d es n) ∨
    (e.1 ≤ d ∧ n ≥ e.2 ∧ paymentLedger d es (n-e.2))

theorem paid_agrees (d : Int) (entries : List (Int × Nat)) (n : Nat) :
    paidThrough d entries = n ↔ paymentLedger d entries n := by
  induction entries generalizing n with
  | nil => simp [paymentLedger,paidThrough,eq_comm]
  | cons e es ih =>
    by_cases h : e.1 ≤ d <;> simp [paymentLedger,← ih,paidThrough,h] <;> omega

def amountRun (p : Account) (x : FinalPayment) : Outcome FinalCharges :=
  let article := if p == .motorFuel || p == .diesel then
      match x.source with
      | .articleOfSameChapter _ => true
      | _ => false
    else (petitionArticles p).contains x.source
  let last := x.finalDay + x.consecutiveHolidaysStartingOnFinalDay
  ordinaryWhen (x.account == p && article)
    ⟨x.finalDay,last,if last ≤ x.asOfEndOfDay then x.principalCents - paidThrough last x.paidOrCreditedToPrincipal else 0,
     if p == .motorFuel then .agencyFurnishesCopyFileWithAgencyPayController
       else if p == .diesel then .agencyFurnishesCopyFileWithAgencyPayAgency else .noAdditionalDirectionHere⟩

def amountDueLaw (p : Account) (x : FinalPayment) : Outcome FinalCharges → Prop :=
  effectLaw (p = x.account ∧
    (((p = .diesel ∨ p = .motorFuel) ∧ ∃ a, x.source = .articleOfSameChapter a) ∨
      (p ≠ .diesel ∧ p ≠ .motorFuel ∧ x.source ∈ petitionArticles p))) fun r =>
    r.determinationDueInFullOnFinalityDay = x.finalDay ∧
    r.lastTimelyPaymentDay - x.finalDay = x.consecutiveHolidaysStartingOnFinalDay ∧
    (∃ n, paymentLedger r.lastTimelyPaymentDay x.paidOrCreditedToPrincipal n ∧
      (if x.asOfEndOfDay < r.lastTimelyPaymentDay ∨ n ≥ x.principalCents then r.addedPenaltyTenthsOfCent = 0
       else n + r.addedPenaltyTenthsOfCent = x.principalCents)) ∧
    (r.remittanceAndCopy =
      if p = .diesel then .agencyFurnishesCopyFileWithAgencyPayAgency
      else if p = .motorFuel then .agencyFurnishesCopyFileWithAgencyPayController else .noAdditionalDirectionHere)

theorem amountDue_agrees (p : Account) (x : FinalPayment) (y : Outcome FinalCharges) :
    amountRun p x = y ↔ amountDueLaw p x y := by
  apply effect_agrees
  · cases x.source <;> simp <;> grind
  · rintro ⟨d,pay,a,method⟩; simp [← paid_agrees]; grind

def unpaid (p : Account) : FinalPayment :=
  ⟨p,(petitionRequest p).source,130,2,50000,[(132,20000),(133,30000)],140⟩

def amountDue (p : Account) : Rule :=
  rule (amountDueLaw p) (amountRun p) (amountDue_agrees p) (unpaid p)

theorem pay_by_next_business_day :
    amountRun .sales (unpaid .sales) = .ordinary ⟨130,132,30000,.noAdditionalDirectionHere⟩ ∧
    amountRun .diesel {unpaid .diesel with asOfEndOfDay := 131} =
      .ordinary ⟨130,132,0,.agencyFurnishesCopyFileWithAgencyPayAgency⟩ ∧
    orderRun .motorFuel ⟨.motorFuel,true,false,true,.fuelSupplier,⟨true,true,.none⟩⟩ =
      .needs "Effective service of the order or decision on the proper recipient" := by decide +kernel

end TaxLaw.CheckCalifornia
