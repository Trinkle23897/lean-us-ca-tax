import TaxLaw.CheckCaliforniaParcelDamage
import TaxLaw.BusinessDays

namespace TaxLaw.CheckCalifornia
open Lean California StatutoryCheck StateProcedureLaw

def nextTaxDay (d day : Date) : Prop :=
  let april : Date := ⟨d.year,4,10⟩
  let december : Date := ⟨d.year,12,10⟩
  (day = april ∧ d.stamp < april.stamp) ∨
  (day = december ∧ d.stamp ≥ april.stamp ∧ d.stamp < december.stamp) ∨
  (day = ⟨d.year+1,4,10⟩ ∧ d.stamp ≥ december.stamp)

theorem nextDay_agrees (d day : Date) : Parcel.nextPay d = day ↔ nextTaxDay d day := by
  unfold Parcel.nextPay Parcel.following nextTaxDay
  simp only [Date.stamp]
  grind

def deferralTrigger (q : Bool) (x : DisasterInstallment) (t : Date) : Prop :=
  (q ∧ t = ⟨1989,12,10⟩) ∨ (¬q ∧ nextTaxDay x.property.lastDamaged t)

theorem deferralTrigger_agrees (q : Bool) (x : DisasterInstallment) (t : Date) :
    nextDisasterInstallment q x = t ↔ deferralTrigger q x t := by
  cases q <;> simp [nextDisasterInstallment,deferralTrigger,←nextDay_agrees,eq_comm]

structure DisasterFiling where
  claim : DisasterInstallment
  nonworkingHolidays : List Date
  deriving Repr, ToJson, FromJson

def filingCutoff (q : Bool) (x : DisasterFiling) : Option Date :=
  Returns.following (nextDisasterInstallment q x.claim) x.nonworkingHolidays

def filesOnTime (q : Bool) (x : DisasterFiling) (filed : Option Date) : Bool :=
  filed.any fun d => d.valid && d.stamp ≥ x.claim.disaster.firstOccurrence.stamp &&
    (filingCutoff q x).any (fun last => d.stamp ≤ last.stamp)

def filedBeforeNext (q : Bool) (x : DisasterFiling) (filed : Option Date) : Prop :=
  ∃ day last nominal, filed = some day ∧ deferralTrigger q x.claim nominal ∧
    Returns.following nominal x.nonworkingHolidays = some last ∧ day.valid ∧
    day.stamp ≤ last.stamp ∧ day.stamp ≥ x.claim.disaster.firstOccurrence.stamp

theorem timelyRelief_agrees (q : Bool) (x : DisasterFiling) (f : Option Date) :
    filesOnTime q x f = true ↔ filedBeforeNext q x f := by
  simp [filesOnTime,filingCutoff,filedBeforeNext,←deferralTrigger_agrees,Option.any_eq_true]
  grind

def appliesForDelay (regular q : Bool) (x : DisasterFiling) : Bool :=
  let c := x.claim
  c.claimantIsOwner && qualifiesAsDisasterParcel q c.disaster c.property &&
    filesOnTime q x c.deferralFiledWithAssessor &&
    (filesOnTime q x c.reassessmentClaim170 || (regular && !q && c.reassessedOtherwise170))

def withReassessment (regular q : Bool) (x : DisasterFiling) : Prop :=
  let c := x.claim
  filedBeforeNext q x c.deferralFiledWithAssessor ∧
  (filedBeforeNext q x c.reassessmentClaim170 ∨ (c.reassessedOtherwise170 ∧ regular ∧ ¬q)) ∧
  entitledProperty q false c.disaster c.property ∧ c.claimantIsOwner

theorem withApplication_agrees (r q : Bool) (x : DisasterFiling) :
    appliesForDelay r q x = true ↔ withReassessment r q x := by
  simp [appliesForDelay,withReassessment,baseAsset,asset_agrees,timelyRelief_agrees]; grind

def filingCalendarInfo := "Supply the business-day calendar for the county filing deadline."

structure DisasterTerms where
  eligibleCounty : Bool
  meetsSubstantialDamageThreshold : Bool
  eligibleProperty : Bool
  fullCashValueAuthority : Nat
  nextInstallmentForEligibleProperty : Option Date
  timelyOwnerDeferralClaimAlongsideReassessment : Bool
  deriving Repr, ToJson, DecidableEq

def disasterTermsRun (q : Bool) (f : DisasterFiling) : Outcome DisasterTerms :=
  let x := f.claim
  let ok := qualifiesAsDisasterParcel q x.disaster x.property
  recordWhen (!q || x.disaster.october1989EarthquakeOrAftershock)
    (!ok || (filingCutoff q f).isSome) filingCalendarInfo
    ⟨declaredCounty q x.disaster,severity q false x.property,ok,110,
      if ok then some (nextDisasterInstallment q x) else none,
      appliesForDelay false q f && (x.regularCurrentYearOrFirstFY1989 || x.supplementalCurrentOrFY1989)⟩

def disasterTermsLaw (q : Bool) (f : DisasterFiling) : Outcome DisasterTerms → Prop :=
  let x := f.claim
  recordLaw (q → x.disaster.october1989EarthquakeOrAftershock)
    (entitledProperty q false x.disaster x.property → filingCutoff q f ≠ none) filingCalendarInfo fun r =>
    (r.eligibleCounty ↔ eligibleDistrict q x.disaster) ∧
    (r.eligibleProperty ↔ entitledProperty q false x.disaster x.property) ∧
    (r.meetsSubstantialDamageThreshold ↔ substantialLoss q false x.property) ∧
    r.fullCashValueAuthority = 110 ∧
    (∀ t, r.nextInstallmentForEligibleProperty = some t ↔ r.eligibleProperty ∧ deferralTrigger q x t) ∧
    (r.timelyOwnerDeferralClaimAlongsideReassessment ↔
      (x.supplementalCurrentOrFY1989 ∨ x.regularCurrentYearOrFirstFY1989) ∧ withReassessment false q f)

theorem disasterTerms_agree (q : Bool) (u : DisasterFiling) (y : Outcome DisasterTerms) :
    disasterTermsRun q u = y ↔ disasterTermsLaw q u y := by
  apply record_agrees
  · simp; grind
  · cases filingCutoff q u <;> simp [baseAsset,←asset_agrees]
  · rintro ⟨a,b,c,d,e,f⟩
    rw [DisasterTerms.mk.injEq,bool_equivalence _ a,bool_equivalence _ b,bool_equivalence _ c,
       bool_equivalence _ f,option_iff_some _ e]
    simp only [baseAsset,←declared_agrees,←asset_agrees,←deferralTrigger_agrees,
      ←severity_agrees,←withApplication_agrees]
    cases disasterAsset q false u.claim.disaster u.claim.property <;> simp <;> grind

def ownerReliefExample (q : Bool) := if q then aftershockClaim else wildfireClaim

def disasterDefinitions (q : Bool) : Rule := rule (disasterTermsLaw q) (disasterTermsRun q)
  (disasterTerms_agree q) ⟨ownerReliefExample q,[]⟩

def regularRight (q : Bool) (x : DisasterFiling) : Prop :=
  x.claim.regularCurrentYearOrFirstFY1989 ∧ ¬x.claim.paidByImpound ∧ withReassessment true q x

def regularFiling (q : Bool) (x : DisasterFiling) : Bool :=
  appliesForDelay true q x && x.claim.regularCurrentYearOrFirstFY1989 && !x.claim.paidByImpound

theorem regularRight_agrees (q : Bool) (x : DisasterFiling) :
    regularFiling q x = true ↔ regularRight q x := by
  simp [regularFiling,regularRight,withApplication_agrees]; grind

/-- The separate section 2610.5 cancellation rights and executive orders
    still apply to any proposed penalty. -/
structure DisasterDelay where
  firstProtectedDueDay : Date
  penaltyAndInterestDeferredPendingNotice : Bool
  correctedOrDeniedDue : Option Date
  delinquencyAndPenaltyIfUnpaidAfterDateSubjectTo2610_5 : Bool
  badFaithPenaltyForNonpayment : Bool
  deriving Repr, ToJson, DecidableEq

def latestBillDate (a b t : Date) : Prop :=
  (b.stamp > a.stamp ∧ t = b) ∨ (b.stamp ≤ a.stamp ∧ t = a)

theorem laterBill_agrees (a b t : Date) : Parcel.later a b = t ↔ latestBillDate a b t := by
  unfold Parcel.later latestBillDate; grind

def payoffDay (q : Bool) (x : DisasterInstallment) (day : Date) : Prop :=
  regularDecisionUsable x ∧
  match x.decision with
  | .pending => False
  | .approved sent =>
    (q ∧ ∃ received, x.correctedBillReceived = some received ∧ received.valid ∧
          received.stamp ≥ sent.stamp ∧ day = Statute.plusDays 30 received) ∨
    (¬q ∧ ∃ due, deferralTrigger q x due ∧ latestBillDate due (Statute.plusDays 30 sent) day)
  | .denied printed postmarked =>
    ¬q ∧ ∃ sent due, latestBillDate printed postmarked sent ∧
      deferralTrigger q x due ∧ latestBillDate due (Statute.plusDays 30 sent) day

def correctedDate (q : Bool) (x : DisasterInstallment) : Option Date := do
  guard (regularDecisionUsable x)
  let sent ← Parcel.dateFrom x.decision
  if q then
    guard (reassessmentComplete x)
    let received ← x.correctedBillReceived
    guard (received.valid && sent.stamp ≤ received.stamp)
    return Statute.plusDays 30 received
  return Parcel.later (nextDisasterInstallment false x) (Statute.plusDays 30 sent)

theorem payoffDay_agrees (q : Bool) (x : DisasterInstallment) (day : Date) :
    correctedDate q x = some day ↔ payoffDay q x day := by
  unfold correctedDate payoffDay
  simp only [←deferralTrigger_agrees,←laterBill_agrees]
  cases hd : x.decision <;> cases q <;>
    simp [Parcel.dateFrom,reassessmentComplete,hd,Option.bind_eq_some_iff,guard] <;> grind

def badFaithAfterDelay (q : Bool) (x : DisasterFiling) : Bool :=
  x.claim.lackOfGoodFaithFoundAfterReassessment && (filingCutoff q x).any (billUnpaidAfter x.claim)

def regularDelayRun (q : Bool) (f : DisasterFiling) : Outcome DisasterDelay :=
  let x := f.claim
  let d := correctedDate q x
  let decided := reassessmentComplete x || assessorDeniedRelief x
  if (filingCutoff q f).isNone then .needs filingCalendarInfo
  else recordWhen (regularFiling q f) (!decided || d.isSome)
    "Corrected bill or denial and required trigger dates. Section 197.1 only supplies a corrected-bill clock."
    ⟨nextDisasterInstallment q x,true,d,decided,badFaithAfterDelay q f⟩

def regularDelayLaw (q : Bool) (f : DisasterFiling) : Outcome DisasterDelay → Prop :=
  let x := f.claim
  let decided := x.decision ≠ .pending
  if filingCutoff q f = none then fun y => y = .needs filingCalendarInfo
  else recordLaw (regularRight q f) (decided → ∃ due, payoffDay q x due)
    "Corrected bill or denial and required trigger dates. Section 197.1 only supplies a corrected-bill clock."
    fun r =>
      deferralTrigger q x r.firstProtectedDueDay ∧ r.penaltyAndInterestDeferredPendingNotice ∧
      (∀ due, r.correctedOrDeniedDue = some due ↔ payoffDay q x due) ∧
      (r.delinquencyAndPenaltyIfUnpaidAfterDateSubjectTo2610_5 ↔ decided) ∧
      (r.badFaithPenaltyForNonpayment ↔ x.lackOfGoodFaithFoundAfterReassessment ∧
         ∃ u d, x.unpaidAsOf = some u ∧ u.valid ∧ filingCutoff q f = some d ∧ u.stamp > d.stamp)

theorem regularDelay_agrees (q : Bool) (f : DisasterFiling) (y : Outcome DisasterDelay) :
    regularDelayRun q f = y ↔ regularDelayLaw q f y := by
  have k : (reassessmentComplete f.claim || assessorDeniedRelief f.claim) = true ↔
      f.claim.decision ≠ .pending := by
    unfold reassessmentComplete assessorDeniedRelief
    cases f.claim.decision <;> simp
  cases hc : filingCutoff q f with
  | none => simp [regularDelayRun,regularDelayLaw,hc,eq_comm]
  | some last =>
    simp only [regularDelayRun,regularDelayLaw,hc,Option.isNone_some,Bool.false_eq_true,
      Option.some_ne_none,↓reduceIte]
    apply record_agrees (regularRight_agrees q f)
    · simp only [←payoffDay_agrees,←k]
      cases correctedDate q f.claim <;> simp
    · rintro ⟨a,b,c,d,e⟩
      rw [DisasterDelay.mk.injEq,option_iff_some _ c,bool_equivalence _ d,bool_equivalence _ e]
      simp only [←deferralTrigger_agrees,←payoffDay_agrees,k]
      simp [badFaithAfterDelay,hc,billUnpaidAfter,Option.any_eq_true]

def regularDisaster (q : Bool) : Rule := rule (regularDelayLaw q) (regularDelayRun q)
  (regularDelay_agrees q) ⟨ownerReliefExample q,[]⟩

theorem filing_and_actual_reassessment_are_distinct :
    let x : DisasterFiling := ⟨{wildfireClaim with reassessedOtherwise170 := true, reassessmentClaim170 := none},[]⟩
    ¬appliesForDelay false false x ∧ regularFiling false x := by decide +kernel

theorem disaster_delay_variants :
    regularDelayRun true ⟨wildfireClaim,[]⟩ = .outside ∧
    regularDelayRun false ⟨wildfireClaim,[]⟩ = .ordinary ⟨⟨2025,4,10⟩,true,some ⟨2025,4,10⟩,true,false⟩ ∧
    regularDelayRun true ⟨aftershockClaim,[]⟩ = .ordinary ⟨⟨1989,12,10⟩,true,some ⟨1990,2,7⟩,true,false⟩ := by
  decide +kernel

end TaxLaw.CheckCalifornia
