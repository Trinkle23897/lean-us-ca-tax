import TaxLaw.CheckCaliforniaDisasterOrdinance

namespace TaxLaw.CheckCalifornia
open Lean California StatutoryCheck StateProcedureLaw

def regularFloodClaim (x : PropertyDeferral) : Bool :=
  let c := x.claim
  floodHome x && c.claimantIsOwner && x.fiscalYearStart == 1985 && x.originalBillInstallment == 2 &&
    c.regularCurrentYearOrFirstFY1989 && stormDeadline x c.reassessmentClaim170 &&
    stormDeadline x c.deferralFiledWithAssessor

def requestForApril (x : PropertyDeferral) : Prop :=
  withinFloodWindow x x.claim.deferralFiledWithAssessor ∧ withinFloodWindow x x.claim.reassessmentClaim170 ∧
  februaryHome x ∧ x.claim.claimantIsOwner ∧ x.originalBillInstallment = 2 ∧
    x.fiscalYearStart = 1985 ∧ x.claim.regularCurrentYearOrFirstFY1989

theorem floodClaim_agrees (x : PropertyDeferral) : regularFloodClaim x = true ↔ requestForApril x := by
  simp [regularFloodClaim,requestForApril,stormDeadline_agrees,floodHome_agrees]; grind

structure StormExplanation where
  eligibleCounty : Bool
  eligibleHome : Bool
  regularOwnerClaimByApril10 : Bool
  countyMustMakeAllReasonableEffortsToInformEligibleOwners : Bool
  immediateDamageReliefAndPreserveOperatingRevenueForFiscalYear : Nat
  deriving Repr, ToJson, DecidableEq

def stormTermsRun (x : PropertyDeferral) : Outcome StormExplanation :=
  let eligible := reliefCounty .storms1986 x.claim.disaster x.proclaimedStormOrFlood
  ordinaryWhen (x.proclaimedStormOrFlood && x.claim.disaster.firstOccurrence.stamp ≤ 19860228 &&
      19860201 ≤ x.claim.disaster.lastOccurrence.stamp)
    ⟨eligible,floodHome x,regularFloodClaim x,eligible,1985⟩

def stormTermsLaw (x : PropertyDeferral) : Outcome StormExplanation → Prop :=
  let d := x.claim.disaster
  effectLaw (d.lastOccurrence.stamp ≥ 19860201 ∧ x.proclaimedStormOrFlood ∧ d.firstOccurrence.stamp ≤ 19860228) fun r =>
    (r.eligibleHome ↔ februaryHome x) ∧
    (r.eligibleCounty ↔ inReliefCounty .storms1986 d x.proclaimedStormOrFlood) ∧
    (r.regularOwnerClaimByApril10 ↔ requestForApril x) ∧
    r.countyMustMakeAllReasonableEffortsToInformEligibleOwners = r.eligibleCounty ∧
    r.immediateDamageReliefAndPreserveOperatingRevenueForFiscalYear = 1985

theorem stormTerms_agree (x : PropertyDeferral) (y : Outcome StormExplanation) :
    stormTermsRun x = y ↔ stormTermsLaw x y := by
  apply effect_agrees
  · simp; grind
  · rintro ⟨a,b,c,d,e⟩
    simp only [StormExplanation.mk.injEq,←reliefCounty_agrees,←floodHome_agrees,←floodClaim_agrees]
    rw [←bool_equivalence _ a,←bool_equivalence _ b,←bool_equivalence _ c]
    grind

def february1986 : Rule :=
  rule stormTermsLaw stormTermsRun stormTerms_agree (propertyStatement .storms1986)

def stormDue (x : DisasterInstallment) : Option Date :=
  match x.decision with
  | .approved issued => some (Statute.plusDays 30 issued)
  | _ => none

def regularStormRun (x : PropertyDeferral) : Outcome DisasterDelay :=
  let c := x.claim
  let due := stormDue c
  let day : Date := ⟨1986,4,10⟩
  let badFaith := c.lackOfGoodFaithFoundAfterReassessment && billUnpaidAfter c day
  recordWhen (regularFloodClaim x && febDamage x && x.damageDuringFebruary1986Dollars ≥ 10000 && x.reassessmentFollowed170b && !c.paidByImpound)
    (regularDecisionUsable c && !assessorDeniedRelief c)
    "Section 185 requires the issuance date of a corrected bill"
    ⟨day,true,due,due.isSome,badFaith⟩

def regularStormLaw (x : PropertyDeferral) : Outcome DisasterDelay → Prop :=
  let c := x.claim
  recordLaw (requestForApril x ∧ februaryDamage x ∧ x.damageDuringFebruary1986Dollars > 9999 ∧ ¬c.paidByImpound ∧ x.reassessmentFollowed170b)
    (regularDecisionUsable c ∧ (c.decision = .pending ∨ ∃ t, c.decision = .approved t))
    "Section 185 requires the issuance date of a corrected bill" fun r =>
    r.firstProtectedDueDay = ⟨1986,4,10⟩ ∧ r.penaltyAndInterestDeferredPendingNotice ∧
    (∀ t, r.correctedOrDeniedDue = some t ↔ ∃ issued, c.decision = .approved issued ∧ Statute.plusDays 30 issued = t) ∧
    (r.delinquencyAndPenaltyIfUnpaidAfterDateSubjectTo2610_5 ↔ r.correctedOrDeniedDue ≠ none) ∧
    (r.badFaithPenaltyForNonpayment ↔ c.lackOfGoodFaithFoundAfterReassessment ∧
      ∃ u, c.unpaidAsOf = some u ∧ u.valid ∧ u.stamp > 19860410)

theorem regularStorm_agrees (x : PropertyDeferral) (y : Outcome DisasterDelay) :
    regularStormRun x = y ↔ regularStormLaw x y := by
  apply record_agrees
  · simp [floodClaim_agrees,februaryDamage_agrees]; grind
  · cases h : x.claim.decision <;> simp [assessorDeniedRelief,h]
  · rintro ⟨a,b,c,d,e⟩
    rw [DisasterDelay.mk.injEq,option_iff_some _ c,bool_equivalence _ d,bool_equivalence _ e]
    cases h : x.claim.decision <;> cases c <;>
      simp [h,stormDue,billUnpaidAfter,Option.any_eq_true,Date.stamp] <;> grind

def februarySecured : Rule :=
  rule regularStormLaw regularStormRun regularStorm_agrees (propertyStatement .storms1986)

structure CountyPostponement where
  claim : DisasterInstallment
  statutorySecondInstallment : Date
  regularSecuredRoll : Bool
  previousInstallmentFiscalStart : Nat
  secondInstallmentFiscalStart : Nat
  firstInstallmentAlreadyDeferredUnder194_1 : Bool
  ordinancePostponesSecond : Bool
  ordinancePostponesPrevious : Bool
  governorSpecifiedReimbursementInEmergencyProclamation : Bool
  deriving Repr, ToJson, FromJson

structure CountyOrdinancePower where
  mayPostponeByOrdinance : Bool
  secondInstallmentPostponed : Bool
  previousInstallmentPostponed : Bool
  statutoryPostponementEnd : Date
  stateReimbursementPermitted : Bool
  deriving Repr, ToJson, DecidableEq

def postponeRun (q : Bool) (x : CountyPostponement) : Outcome CountyOrdinancePower :=
  let second := x.statutorySecondInstallment
  let nominal := if q then (⟨1990,4,10⟩ : Date) else Parcel.nextPay (nextDisasterInstallment false x.claim)
  let rightBill := second == nominal && x.regularSecuredRoll && x.claim.property.county == x.claim.disaster.county
  let previous := if q then x.previousInstallmentFiscalStart == 1988 else x.firstInstallmentAlreadyDeferredUnder194_1
  let p := rightBill && previous && x.ordinancePostponesPrevious
  let s := rightBill && (!q || x.secondInstallmentFiscalStart == 1989) && x.ordinancePostponesSecond
  ordinaryWhen (declaredCounty q x.claim.disaster)
    ⟨true,s,p,Parcel.nextPay nominal,!q && (s || p) && x.governorSpecifiedReimbursementInEmergencyProclamation⟩

def postponeLaw (q : Bool) (x : CountyPostponement) : Outcome CountyOrdinancePower → Prop :=
  let day := if q then (⟨1990,4,10⟩ : Date) else Parcel.nextPay (nextDisasterInstallment false x.claim)
  let both := day = x.statutorySecondInstallment ∧ x.claim.disaster.county = x.claim.property.county ∧ x.regularSecuredRoll
  effectLaw (eligibleDistrict q x.claim.disaster) fun r =>
    r.mayPostponeByOrdinance ∧ nextTaxDay day r.statutoryPostponementEnd ∧
    (r.secondInstallmentPostponed ↔ x.ordinancePostponesSecond ∧ both ∧ (q → x.secondInstallmentFiscalStart = 1989)) ∧
    (r.previousInstallmentPostponed ↔ x.ordinancePostponesPrevious ∧ both ∧
       (q → x.previousInstallmentFiscalStart = 1988) ∧ (¬q → x.firstInstallmentAlreadyDeferredUnder194_1)) ∧
    (r.stateReimbursementPermitted ↔ x.governorSpecifiedReimbursementInEmergencyProclamation ∧ ¬q ∧
      (r.previousInstallmentPostponed ∨ r.secondInstallmentPostponed))

theorem postpone_agrees (q : Bool) (x : CountyPostponement) (y : Outcome CountyOrdinancePower) :
    postponeRun q x = y ↔ postponeLaw q x y := by
  apply effect_agrees (declared_agrees q x.claim.disaster)
  rintro ⟨a,b,c,d,e⟩
  rw [CountyOrdinancePower.mk.injEq,bool_equivalence _ b,bool_equivalence _ c,bool_equivalence _ e]
  simp only [←nextDay_agrees]
  cases q <;> simp <;> grind

def postponeTwo (q : Bool) : Rule :=
  let c := ownerReliefExample q
  rule (postponeLaw q) (postponeRun q) (postpone_agrees q)
    ⟨c,Parcel.nextPay (nextDisasterInstallment q c),true,if q then 1988 else 2024,
     if q then 1989 else 2025,!q,true,true,false⟩

theorem original_storm_clock :
    let x := propertyStatement .storms1986
    regularStormRun x = .ordinary ⟨⟨1986,4,10⟩,true,some ⟨1986,5,30⟩,true,false⟩ ∧
    regularStormRun {x with claim := {x.claim with paidByImpound := true}} = .outside := by decide +kernel

theorem bad_faith_before_corrected_bill :
    let x := propertyStatement .storms1986
    let c := {x.claim with
      decision := .pending, lackOfGoodFaithFoundAfterReassessment := true, unpaidAsOf := some ⟨1986,5,1⟩}
    regularStormRun {x with claim := c} = .ordinary ⟨⟨1986,4,10⟩,true,none,false,true⟩ := by decide +kernel

end TaxLaw.CheckCalifornia
