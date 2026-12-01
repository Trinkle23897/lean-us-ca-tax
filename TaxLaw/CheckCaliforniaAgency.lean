import TaxLaw.CheckCaliforniaFilings

namespace TaxLaw.CheckCalifornia
open Lean StatutoryCheck

def ordinaryWhen {E} (here : Bool) (e : E) : Outcome E := if here then .ordinary e else .outside

def effectLaw {E} (here : Prop) (description : E → Prop) : Outcome E → Prop
  | .outside => ¬here
  | .ordinary a => here ∧ description a
  | _ => False

theorem effect_agrees {E} {here : Prop} {test : Bool} {description : E → Prop} {e : E}
    (h : test = true ↔ here) (d : ∀ a, e = a ↔ description a) (y : Outcome E) :
    ordinaryWhen test e = y ↔ effectLaw here description y := by
  cases test <;> cases y <;> simp_all [ordinaryWhen,effectLaw]

theorem bool_equivalence (a b : Bool) : a = b ↔ (b = true ↔ a = true) := by
  cases a <;> cases b <;> simp

structure ElectronicFailure where
  account : Account
  penaltySection : String
  penaltySubdivision : String
  reliefSought : Bool
  filedFactualStatementUnderPenaltyOfPerjury : Bool
  agencyFoundReasonableCause : Bool
  agencyFoundCircumstancesBeyondControl : Bool
  agencyFoundOrdinaryCare : Bool
  agencyFoundAbsenceOfWillfulNeglect : Bool
  deriving Repr, ToJson, FromJson

structure FailureRelief where
  mustRelieveOnAgencyFindings : Bool
  swornFactualStatementStillDueUnderThisSection : Bool
  deriving Repr, DecidableEq, ToJson

def electronicRun (p : Account) (penalty : String) (x : ElectronicFailure) : Outcome FailureRelief :=
  ordinaryWhen (x.account == p && x.penaltySection == penalty && x.penaltySubdivision == "e")
    ⟨x.agencyFoundReasonableCause && x.agencyFoundCircumstancesBeyondControl &&
       x.agencyFoundOrdinaryCare && x.agencyFoundAbsenceOfWillfulNeglect,
     p != .sales && x.reliefSought && !x.filedFactualStatementUnderPenaltyOfPerjury⟩

def electronicLaw (p : Account) (penalty : String) (x : ElectronicFailure) : Outcome FailureRelief → Prop :=
  effectLaw (x.penaltySubdivision = "e" ∧ x.penaltySection = penalty ∧ x.account = p)
    fun a => (a.mustRelieveOnAgencyFindings ↔ x.agencyFoundReasonableCause ∧ x.agencyFoundCircumstancesBeyondControl ∧
      x.agencyFoundOrdinaryCare ∧ x.agencyFoundAbsenceOfWillfulNeglect) ∧
      (a.swornFactualStatementStillDueUnderThisSection ↔
        x.reliefSought ∧ ¬x.filedFactualStatementUnderPenaltyOfPerjury ∧ p ≠ .sales)

theorem electronic_agrees (p : Account) (n : String) (x : ElectronicFailure) (y : Outcome FailureRelief) :
    electronicRun p n x = y ↔ electronicLaw p n x y := by
  apply effect_agrees
  · simp; grind
  · rintro ⟨a,b⟩
    rw [FailureRelief.mk.injEq, bool_equivalence _ a, bool_equivalence _ b]
    simp; grind

def electronic (p : Account) (n : String) : Rule :=
  rule (electronicLaw p n) (electronicRun p n) (electronic_agrees p n) ⟨p,n,"e",true,true,true,true,true,true⟩

structure Overpayment where
  account : Account
  overpaidCents : Nat
  insurerOrSurplusLineBroker : Bool
  agencyFoundIntentional : Bool
  agencyFoundCareless : Bool
  agencyFoundOutsideBonaFideOrderlyDischargeOfReasonablySupposedLiability : Bool
  filedRefundClaim : Bool
  claimantRequestedDeferral : Bool
  deriving Repr, ToJson, FromJson

structure InterestConstraints where
  allInterestOnOverpaymentForbidden : Bool
  mayConditionDeferralOnWaiverLimitedToRequestedPeriod : Bool
  deriving Repr, DecidableEq, ToJson

def interestRun (p : Account) (x : Overpayment) : Outcome InterestConstraints :=
  let insurer := p == .insurance
  let other := if insurer then x.agencyFoundOutsideBonaFideOrderlyDischargeOfReasonablySupposedLiability
    else x.agencyFoundCareless
  ordinaryWhen (x.account == p && (x.overpaidCents > 0 || x.filedRefundClaim))
    ⟨x.overpaidCents > 0 && (x.agencyFoundIntentional || other),
     x.filedRefundClaim && x.claimantRequestedDeferral && (!insurer || x.insurerOrSurplusLineBroker)⟩

def interestLaw (p : Account) (x : Overpayment) : Outcome InterestConstraints → Prop :=
  effectLaw (x.account = p ∧ (x.filedRefundClaim ∨ x.overpaidCents ≠ 0)) fun r =>
    (r.allInterestOnOverpaymentForbidden ↔ x.overpaidCents > 0 ∧
      (x.agencyFoundIntentional ∨ (p ≠ .insurance ∧ x.agencyFoundCareless) ∨
       (p = .insurance ∧ x.agencyFoundOutsideBonaFideOrderlyDischargeOfReasonablySupposedLiability))) ∧
    (r.mayConditionDeferralOnWaiverLimitedToRequestedPeriod ↔
       (p = .insurance → x.insurerOrSurplusLineBroker) ∧ x.claimantRequestedDeferral ∧ x.filedRefundClaim)

theorem interest_agrees (p : Account) (x : Overpayment) (y : Outcome InterestConstraints) :
    interestRun p x = y ↔ interestLaw p x y := by
  apply effect_agrees
  · simp; grind
  · rintro ⟨a,b⟩
    rw [InterestConstraints.mk.injEq, bool_equivalence _ a, bool_equivalence _ b]
    by_cases h : p = .insurance <;> simp [h] <;> grind

def interest (p : Account) : Rule :=
  rule (interestLaw p) (interestRun p) (interest_agrees p) ⟨p,2100,true,false,false,false,true,true⟩

inductive Delivery where
  | mail | personalService | electronic | other | noCertificate
  deriving Repr, DecidableEq, ToJson, FromJson
inductive Officer where
  | agency | agencyEmployee | agentOutsideAgency | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure ProofOfNotice where
  account : Account
  noticeRequiredInPart : Bool
  partProvidesForMailOrService : Bool
  specificMethodOtherwiseRequired : Bool
  administrativeOrCourtProceeding : Bool
  certifyingParty : Officer
  methodStatedOnCertificate : Delivery
  deriving Repr, ToJson, FromJson

structure EvidenceOfService where
  primaFacieProofOfFactAndRegularity : Bool
  mayMailOrServePersonallyLikeDeficiencyNotice : Bool
  deriving Repr, DecidableEq, ToJson

def certificateRun (p : Account) (x : ProofOfNotice) : Outcome EvidenceOfService :=
  let signed := x.certifyingParty == .agency || x.certifyingParty == .agencyEmployee
  let delivered := x.methodStatedOnCertificate == .mail || x.methodStatedOnCertificate == .personalService
  ordinaryWhen (x.account == p && (x.noticeRequiredInPart || x.partProvidesForMailOrService))
    ⟨signed && delivered && x.administrativeOrCourtProceeding && x.noticeRequiredInPart,
     x.partProvidesForMailOrService && !x.specificMethodOtherwiseRequired⟩

def certificateLaw (p : Account) (x : ProofOfNotice) : Outcome EvidenceOfService → Prop :=
  effectLaw (x.account = p ∧ (x.noticeRequiredInPart ∨ x.partProvidesForMailOrService)) fun r =>
    (r.primaFacieProofOfFactAndRegularity ↔ x.noticeRequiredInPart ∧ x.administrativeOrCourtProceeding ∧
      (x.certifyingParty = .agency ∨ x.certifyingParty = .agencyEmployee) ∧
      (x.methodStatedOnCertificate = .mail ∨ x.methodStatedOnCertificate = .personalService)) ∧
    (r.mayMailOrServePersonallyLikeDeficiencyNotice ↔
      ¬x.specificMethodOtherwiseRequired ∧ x.partProvidesForMailOrService)

theorem certificate_agrees (p : Account) (x : ProofOfNotice) (y : Outcome EvidenceOfService) :
    certificateRun p x = y ↔ certificateLaw p x y := by
  apply effect_agrees
  · simp
  · rintro ⟨a,b⟩
    rw [EvidenceOfService.mk.injEq, bool_equivalence _ a, bool_equivalence _ b]
    simp; grind

def certificate (p : Account) : Rule :=
  rule (certificateLaw p) (certificateRun p) (certificate_agrees p) ⟨p,true,true,false,true,.agencyEmployee,.mail⟩

theorem separate_findings :
    interestRun .insurance ⟨.insurance,1,true,false,true,false,true,true⟩ = .ordinary ⟨false,true⟩ ∧
    interestRun .sales ⟨.sales,1,true,false,true,false,true,true⟩ = .ordinary ⟨true,true⟩ ∧
    electronicRun .oil "46160" ⟨.oil,"46160","f",true,true,true,true,true,true⟩ = .outside ∧
    certificateRun .oil ⟨.oil,true,true,true,true,.agency,.mail⟩ = .ordinary ⟨true,false⟩ := by decide +kernel

end TaxLaw.CheckCalifornia
