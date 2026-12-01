import TaxLaw.CheckCaliforniaAdjustedRates
import TaxLaw.CheckCaliforniaJudgment

namespace TaxLaw.CheckCalifornia
open Lean California StatutoryCheck

inductive WarrantOfficer where
  | controller | franchiseTaxBoard | boardOfEqualization | cdtfa | other
  deriving Repr, DecidableEq, ToJson, FromJson

def selectsDate : Account → WarrantOfficer
  | .insurance => .controller
  | .income => .franchiseTaxBoard
  | .privateRail | .alcohol => .boardOfEqualization
  | _ => .cdtfa

inductive SettlementDate where
  | credit (allowed : Date)
  | refund (warrant : Date) (officer : WarrantOfficer) (selected : Date)
  deriving Repr, ToJson, FromJson

def interestEnd : SettlementDate → Date
  | .credit d | .refund _ _ d => d

def allowedInterestCutoff (p : Account) (paid : Date) (e : SettlementDate) : Bool :=
  paid.valid && (interestEnd e).valid && paid.stamp ≤ (interestEnd e).stamp &&
    match e with
    | .credit _ => true
    | .refund w who d =>
      who == selectsDate p && w.valid && civilDay d < civilDay w && civilDay w ≤ civilDay d + 30

def statutoryPeriod (p : Account) (paid : Date) : SettlementDate → Prop
  | .credit d => paid.valid ∧ d.valid ∧ d.stamp ≥ paid.stamp
  | .refund w who d =>
    paid.stamp ≤ d.stamp ∧ paid.valid ∧ d.valid ∧ w.valid ∧ selectsDate p = who ∧
    1 ≤ civilDay w - civilDay d ∧ civilDay w - civilDay d ≤ 30

theorem allowedInterestCutoff_agrees (p : Account) (paid : Date) (e : SettlementDate) :
    allowedInterestCutoff p paid e = true ↔ statutoryPeriod p paid e := by
  cases e <;> simp [allowedInterestCutoff,statutoryPeriod,interestEnd] <;> grind

inductive AccrualBasis where
  | simpleAnnual65915 | simpleMonthOrFraction65915
  | dailyCompound19521 | annualRateReferencedTo19521
  deriving Repr, DecidableEq, ToJson

structure RefundTerms where
  basis : AccrualBasis
  firstHalf2025RateNumerator : Nat
  secondHalf2025RateNumerator : Nat
  denominator : Nat
  deriving Repr, DecidableEq, ToJson

def judgmentRates (p : Account) (corporation : Bool) : RefundTerms :=
  if p == .privateRail || p == .income then
    ⟨if p == .income then .dailyCompound19521 else .annualRateReferencedTo19521,
      adjustedBase 1 corporation,adjustedBase 7 corporation,100⟩
  else
    ⟨if p == .timber then .simpleMonthOrFraction65915 else .simpleAnnual65915,
      modifiedPercent 1 true, modifiedPercent 7 true, if p == .timber then 1200 else 100⟩

def refundRateTerms (p : Account) (corp : Bool) (r : RefundTerms) : Prop :=
  ((p = .income ∨ p = .privateRail) ∧
   r.basis = (if p = .income then .dailyCompound19521 else .annualRateReferencedTo19521) ∧
   r.denominator = 100 ∧ r.firstHalf2025RateNumerator = (if corp then 5 else 8) ∧
   r.secondHalf2025RateNumerator = (if corp then 4 else 7)) ∨
  (p ≠ .income ∧ p ≠ .privateRail ∧ r.firstHalf2025RateNumerator = 5 ∧ r.secondHalf2025RateNumerator = 4 ∧
   ((p = .timber ∧ r.basis = .simpleMonthOrFraction65915 ∧ r.denominator = 1200) ∨
    (p ≠ .timber ∧ r.basis = .simpleAnnual65915 ∧ r.denominator = 100)))

theorem judgmentRates_agree (p : Account) (c : Bool) (r : RefundTerms) :
    judgmentRates p c = r ↔ refundRateTerms p c r := by
  rcases r with ⟨a,b,d,e⟩
  by_cases h : p = .income ∨ p = .privateRail
  · rcases h with h|h <;> cases c <;>
      simp [h,judgmentRates,refundRateTerms,adjustedBase,wholePercent,auctionYield2025,federalBase2025] <;> grind
  · by_cases timber : p = .timber <;>
      simp [timber,judgmentRates,refundRateTerms,modifiedPercent,wholePercent,auctionYield2025] <;> grind

structure JudgmentTranche where
  courtEnteredJudgment : Bool
  recovery : Recovery
  unlawfulCollectionCents : Nat
  otherOverpaymentCents : Nat
  corporateTaxpayer : Bool
  paidOrCollected : Date
  ending : SettlementDate
  intentionalOverpaymentFoundByBoard : Bool
  boardFoundPaymentOutsideBonaFideOrderlyDischarge : Bool
  insurerOrBrokerFiledRefundClaim : Bool
  requestedBoardDeferral : Bool
  effectiveWaiverForGrantedDeferral : Option (Date × Date)
  deriving Repr, ToJson, FromJson

def interestCapital (p : Account) (x : JudgmentTranche) : Nat :=
  if p == .insurance && (x.intentionalOverpaymentFoundByBoard || x.boardFoundPaymentOutsideBonaFideOrderlyDischarge) then 0
  else x.unlawfulCollectionCents + if p == .income then x.otherOverpaymentCents else 0

def judgmentBasis (p : Account) (x : JudgmentTranche) (principal : Nat) : Prop :=
  let barred := p = .insurance ∧ (x.boardFoundPaymentOutsideBonaFideOrderlyDischarge ∨ x.intentionalOverpaymentFoundByBoard)
  (barred ∧ principal = 0) ∨
  (¬barred ∧ ((p = .income ∧ principal = x.otherOverpaymentCents + x.unlawfulCollectionCents) ∨
              (p ≠ .income ∧ principal = x.unlawfulCollectionCents)))

theorem interestCapital_agrees (p : Account) (x : JudgmentTranche) (n : Nat) :
    interestCapital p x = n ↔ judgmentBasis p x n := by
  simp [interestCapital,judgmentBasis]
  grind

def judgmentOffset (p : Account) (x : Recovery) : Outcome Allocation :=
  match p with
  | .cigarettes => judgmentRun p .samePartAmounts x
  | .useFuel => judgmentRun p .fuelAmounts x
  | _ => .outside

def offsetRequired (p : Account) (x : Recovery) (a : Outcome Allocation) : Prop :=
  (p = .useFuel ∧ judgmentLaw p .fuelAmounts x a) ∨
  (p = .cigarettes ∧ judgmentLaw p .samePartAmounts x a) ∨
  (p ≠ .cigarettes ∧ p ≠ .useFuel ∧ a = .outside)

theorem offsetRequired_agrees (p : Account) (x : Recovery) (a : Outcome Allocation) :
    judgmentOffset p x = a ↔ offsetRequired p x a := by
  cases p <;> simp [judgmentOffset,offsetRequired,←judgment_agrees,eq_comm]

structure AwardOrder where
  creditFirstUnderThisSection : Outcome Allocation
  interestBearingPrincipalCents : Nat
  fromPaymentToCutoff : Option (Date × Date)
  requiredRates : RefundTerms
  boardMayConditionDeferralOnWaiver : Bool
  excludeFromInterestPeriod : Option (Date × Date)
  deriving Repr, DecidableEq, ToJson

def recordedDeferral (x : JudgmentTranche) : Bool :=
  x.effectiveWaiverForGrantedDeferral.all fun d => d.1.valid && d.2.valid && d.1.stamp ≤ d.2.stamp

def validWaiver (x : JudgmentTranche) : Prop :=
  ∀ d, x.effectiveWaiverForGrantedDeferral = some d → d.2.valid ∧ d.1.valid ∧ d.1.stamp ≤ d.2.stamp

theorem recordedDeferral_agrees (x : JudgmentTranche) :
    recordedDeferral x = true ↔ validWaiver x := by
  unfold recordedDeferral validWaiver
  cases x.effectiveWaiverForGrantedDeferral <;> simp; grind

def judgmentData := "Supply valid waiver dates and payment and credit dates or a lawful cutoff fixed by the designated official 1 to 30 days before the refund warrant."

def awardInterestRun (p : Account) (x : JudgmentTranche) : Outcome AwardOrder :=
  let n := interestCapital p x
  let waiver := p == .insurance && x.insurerOrBrokerFiledRefundClaim && x.requestedBoardDeferral
  recordWhen (x.recovery.account == p && x.courtEnteredJudgment)
    ((n == 0 || allowedInterestCutoff p x.paidOrCollected x.ending) &&
      (p != .insurance || recordedDeferral x)) judgmentData
    ⟨judgmentOffset p x.recovery,n,
      if n == 0 then none else some (x.paidOrCollected,interestEnd x.ending),
      judgmentRates p x.corporateTaxpayer,waiver,if waiver then x.effectiveWaiverForGrantedDeferral else none⟩

def awardInterestLaw (p : Account) (x : JudgmentTranche) : Outcome AwardOrder → Prop :=
  recordLaw (x.courtEnteredJudgment ∧ p = x.recovery.account)
    ((p = .insurance → validWaiver x) ∧
      (statutoryPeriod p x.paidOrCollected x.ending ∨ judgmentBasis p x 0)) judgmentData fun a =>
    offsetRequired p x.recovery a.creditFirstUnderThisSection ∧
    judgmentBasis p x a.interestBearingPrincipalCents ∧
    (a.interestBearingPrincipalCents > 0 → a.fromPaymentToCutoff = some (x.paidOrCollected,interestEnd x.ending)) ∧
    (a.interestBearingPrincipalCents = 0 → a.fromPaymentToCutoff = none) ∧
    refundRateTerms p x.corporateTaxpayer a.requiredRates ∧
    (a.boardMayConditionDeferralOnWaiver ↔ x.requestedBoardDeferral ∧ x.insurerOrBrokerFiledRefundClaim ∧ p = .insurance) ∧
    ((a.boardMayConditionDeferralOnWaiver ∧ a.excludeFromInterestPeriod = x.effectiveWaiverForGrantedDeferral) ∨
     (¬a.boardMayConditionDeferralOnWaiver ∧ a.excludeFromInterestPeriod = none))

theorem awardInterest_agrees (p : Account) (x : JudgmentTranche) (y : Outcome AwardOrder) :
    awardInterestRun p x = y ↔ awardInterestLaw p x y := by
  unfold awardInterestRun awardInterestLaw
  simp only []
  apply record_agrees
  · simp; grind
  · simp [allowedInterestCutoff_agrees,interestCapital_agrees,recordedDeferral_agrees]; grind
  · rintro ⟨a,b,c,r,m,n⟩
    rw [AwardOrder.mk.injEq,bool_equivalence _ m]
    simp [←offsetRequired_agrees,←interestCapital_agrees,←judgmentRates_agree]
    grind

def judicialInterest (p : Account) : Rule :=
  rule (awardInterestLaw p) (awardInterestRun p) (awardInterest_agrees p)
    ⟨true,recoverySample p,7800,0,false,⟨2025,5,1⟩,.refund ⟨2025,8,1⟩ (selectsDate p) ⟨2025,7,2⟩,
      false,false,false,false,none⟩

theorem controller_thirty_day_window :
    allowedInterestCutoff .insurance ⟨2025,6,1⟩ (.refund ⟨2025,8,1⟩ .controller ⟨2025,7,2⟩) = true ∧
    allowedInterestCutoff .insurance ⟨2025,6,1⟩ (.refund ⟨2025,8,1⟩ .controller ⟨2025,7,1⟩) = false ∧
    allowedInterestCutoff .insurance ⟨2025,6,1⟩ (.refund ⟨2025,8,1⟩ .controller ⟨2025,8,1⟩) = false ∧
    allowedInterestCutoff .insurance ⟨2025,6,1⟩ (.refund ⟨2025,8,1⟩ .cdtfa ⟨2025,7,2⟩) = false := by decide +kernel

theorem effective_waiver_only (x : JudgmentTranche) (a : AwardOrder)
    (partialGrant : x.effectiveWaiverForGrantedDeferral = some (⟨2025,4,1⟩,⟨2025,4,30⟩))
    (claim : x.insurerOrBrokerFiledRefundClaim) (request : x.requestedBoardDeferral)
    (h : awardInterestRun .insurance x = .ordinary a) :
    a.excludeFromInterestPeriod = some (⟨2025,4,1⟩,⟨2025,4,30⟩) := by
  have l := (awardInterest_agrees .insurance x (.ordinary a)).mp h
  simp [awardInterestLaw,recordLaw,claim,request,partialGrant] at l
  grind

end TaxLaw.CheckCalifornia
