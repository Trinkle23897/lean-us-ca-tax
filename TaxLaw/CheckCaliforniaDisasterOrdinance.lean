import TaxLaw.CheckCaliforniaDeferralClaims

namespace TaxLaw.CheckCalifornia
open Lean California StatutoryCheck StateProcedureLaw

inductive LocalRelief where
  | ordinary | storms1986 | earthquake1989
  deriving Repr, DecidableEq, ToJson, FromJson

def reliefCounty (program : LocalRelief) (d : DeclaredDisaster) (proclaimedFloodsOrStorms : Bool) : Bool :=
  declaredCounty (program == .earthquake1989) d &&
    (program != .storms1986 || (proclaimedFloodsOrStorms && d.firstOccurrence.valid &&
      d.lastOccurrence.valid && d.firstOccurrence.stamp ≤ d.lastOccurrence.stamp &&
      d.firstOccurrence.stamp ≤ 19860228 && 19860201 ≤ d.lastOccurrence.stamp))

def inReliefCounty (program : LocalRelief) (d : DeclaredDisaster) (flood : Bool) : Prop :=
  eligibleDistrict (program == .earthquake1989) d ∧
  (program = .storms1986 → flood ∧ d.firstOccurrence.valid ∧ d.lastOccurrence.valid ∧
      d.firstOccurrence.stamp ≤ min 19860228 d.lastOccurrence.stamp ∧ d.lastOccurrence.stamp ≥ 19860201)

theorem reliefCounty_agrees (program : LocalRelief) (d : DeclaredDisaster) (f : Bool) :
    reliefCounty program d f = true ↔ inReliefCounty program d f := by
  simp [reliefCounty, inReliefCounty,declared_agrees]; grind

structure PropertyDeferral where
  claim : DisasterInstallment
  nonworkingHolidays : List Date
  damageDuringFebruary1986Dollars : Nat
  proclaimedStormOrFlood : Bool
  homeownersExemptionMarch11986 : Bool
  reassessmentFollowed170b : Bool
  fiscalYearStart : Nat
  /-- December 10 is regular installment 1, April 10 is 2. -/
  originalBillInstallment : Nat
  reassessedUnderSupplementalChapter : Bool
  countySupplementalDeferralOrdinance : Bool
  originalDueDelinquent : Date
  unpaidAndNondelinquentCents : Nat
  correctedSupplementMailed : Option Date
  deriving Repr, ToJson, FromJson

def floodHome (x : PropertyDeferral) : Bool :=
  let c := x.claim
  reliefCounty .storms1986 c.disaster x.proclaimedStormOrFlood && c.property.county == c.disaster.county &&
    c.property.kind != .other && x.homeownersExemptionMarch11986

def februaryHome (x : PropertyDeferral) : Prop :=
  x.homeownersExemptionMarch11986 ∧ x.claim.property.kind ∈ [AffectedParcelKind.realty,.manufacturedHome] ∧
    x.claim.disaster.county = x.claim.property.county ∧
    inReliefCounty .storms1986 x.claim.disaster x.proclaimedStormOrFlood

theorem floodHome_agrees (x : PropertyDeferral) : floodHome x = true ↔ februaryHome x := by
  cases h : x.claim.property.kind <;> simp [floodHome,februaryHome,reliefCounty_agrees,h] <;> grind

def febDamage (x : PropertyDeferral) : Bool :=
  let p := x.claim.property
  p.causedByDisaster && p.lastDamaged.valid && p.damageDollars ≥ 10000

def februaryDamage (x : PropertyDeferral) : Prop :=
  let p := x.claim.property
  p.damageDollars > 9999 ∧ p.lastDamaged.valid ∧ p.causedByDisaster

theorem februaryDamage_agrees (x : PropertyDeferral) : febDamage x = true ↔ februaryDamage x := by
  simp [febDamage,februaryDamage]; grind

def stormDeadline (x : PropertyDeferral) (day : Option Date) : Bool :=
  day.any fun d => d.valid && x.claim.disaster.firstOccurrence.stamp ≤ d.stamp && d.stamp ≤ 19860410

def withinFloodWindow (x : PropertyDeferral) (day : Option Date) : Prop :=
  ∃ t, day = some t ∧ t.stamp ≤ 19860410 ∧ t.valid ∧ t.stamp ≥ x.claim.disaster.firstOccurrence.stamp

theorem stormDeadline_agrees (x : PropertyDeferral) (day : Option Date) :
    stormDeadline x day = true ↔ withinFloodWindow x day := by
  cases day <;> simp [stormDeadline,withinFloodWindow]; grind

def qualifiesSupplement (a : LocalRelief) (x : PropertyDeferral) : Bool :=
  let c := x.claim
  let q := a == .earthquake1989
  let terms := match a with
    | .storms1986 => floodHome x && febDamage x &&
        stormDeadline x c.deferralFiledWithAssessor
    | .ordinary | .earthquake1989 => c.supplementalCurrentOrFY1989 &&
        (!q || x.fiscalYearStart == 1989) &&
        qualifiesAsDisasterParcel q c.disaster c.property && filesOnTime q ⟨c,x.nonworkingHolidays⟩ c.deferralFiledWithAssessor
  c.claimantIsOwner && x.countySupplementalDeferralOrdinance && x.reassessedUnderSupplementalChapter &&
    x.unpaidAndNondelinquentCents > 0 && terms

def entitlementToSupplementalDelay (a : LocalRelief) (x : PropertyDeferral) : Prop :=
  let c := x.claim
  let q := a == .earthquake1989
  x.unpaidAndNondelinquentCents ≠ 0 ∧ x.countySupplementalDeferralOrdinance ∧
  x.reassessedUnderSupplementalChapter ∧ c.claimantIsOwner ∧
  (a = .storms1986 → februaryDamage x ∧ februaryHome x ∧
    withinFloodWindow x c.deferralFiledWithAssessor) ∧
  (a = .earthquake1989 → x.fiscalYearStart = 1989) ∧
  (a ≠ .storms1986 → filedBeforeNext q ⟨c,x.nonworkingHolidays⟩ c.deferralFiledWithAssessor ∧
    entitledProperty q false c.disaster c.property ∧ c.supplementalCurrentOrFY1989)

theorem supplementalRight_agrees (a : LocalRelief) (x : PropertyDeferral) :
    qualifiesSupplement a x = true ↔ entitlementToSupplementalDelay a x := by
  cases a <;> simp [qualifiesSupplement,entitlementToSupplementalDelay,baseAsset,asset_agrees,
                    timelyRelief_agrees,februaryDamage_agrees,floodHome_agrees,stormDeadline_agrees] <;> grind

structure SupplementalDelay where
  countyMayAdoptDeferralOrdinance : Bool
  deferredCents : Nat
  supplementalDueDay : Option Date
  deriving Repr, ToJson, DecidableEq

def supplementDelay (a : LocalRelief) (x : PropertyDeferral) : Outcome SupplementalDelay :=
  let ok := qualifiesSupplement a x
  let due := x.correctedSupplementMailed.map fun mailed =>
    Parcel.later (Procedure.monthEndAfter mailed 1) x.originalDueDelinquent
  recordWhen (reliefCounty a x.claim.disaster x.proclaimedStormOrFlood)
    ((a == .storms1986 || (filingCutoff (a == .earthquake1989) ⟨x.claim,x.nonworkingHolidays⟩).isSome) &&
      (!ok || (x.correctedSupplementMailed.all Date.valid && x.originalDueDelinquent.valid &&
       (a != .earthquake1989 || x.originalBillInstallment == 1) &&
       (a != .storms1986 || x.originalBillInstallment == 2))))
    "Filing calendar, corrected supplemental bill and original installment dates"
    ⟨true, if ok then x.unpaidAndNondelinquentCents else 0,if ok then due else none⟩

def supplementalLaw (a : LocalRelief) (x : PropertyDeferral) : Outcome SupplementalDelay → Prop :=
  let right := entitlementToSupplementalDelay a x
  recordLaw (inReliefCounty a x.claim.disaster x.proclaimedStormOrFlood)
    ((a ≠ .storms1986 → filingCutoff (a == .earthquake1989) ⟨x.claim,x.nonworkingHolidays⟩ ≠ none) ∧
     (right → (a = .earthquake1989 → x.originalBillInstallment = 1) ∧
      (a = .storms1986 → x.originalBillInstallment = 2) ∧
      x.originalDueDelinquent.valid ∧ ∀ t, x.correctedSupplementMailed = some t → t.valid))
    "Filing calendar, corrected supplemental bill and original installment dates" fun r =>
    r.countyMayAdoptDeferralOrdinance ∧ (right → r.deferredCents = x.unpaidAndNondelinquentCents) ∧
    (¬right → r.deferredCents = 0) ∧
    ∀ d, r.supplementalDueDay = some d ↔ right ∧ ∃ t, x.correctedSupplementMailed = some t ∧
      latestBillDate (Procedure.monthEndAfter t 1) x.originalDueDelinquent d

theorem supplementDelay_agrees (a : LocalRelief) (x : PropertyDeferral) (y : Outcome SupplementalDelay) :
    supplementDelay a x = y ↔ supplementalLaw a x y := by
  apply record_agrees (reliefCounty_agrees a x.claim.disaster x.proclaimedStormOrFlood)
  · simp only [←supplementalRight_agrees]
    cases filingCutoff (a == .earthquake1989) ⟨x.claim,x.nonworkingHolidays⟩ <;>
      cases x.correctedSupplementMailed <;> simp <;> grind
  · rintro ⟨r,b,c⟩
    rw [SupplementalDelay.mk.injEq,option_iff_some _ c]
    simp only [←supplementalRight_agrees,←laterBill_agrees]
    cases qualifiesSupplement a x <;> simp <;> grind

def stormExample : DisasterInstallment :=
  let d := declaredExample "Sonoma" ⟨1986,2,18⟩
  ⟨d,damagedHome d.county d.firstOccurrence,true,true,false,false,
     some ⟨1986,3,10⟩,false,some ⟨1986,3,10⟩,.approved ⟨1986,4,30⟩,none,false,none⟩

def propertyStatement (a : LocalRelief) : PropertyDeferral :=
  let q := a == .earthquake1989
  let storm := a == .storms1986
  let c := if storm then stormExample else ownerReliefExample q
  ⟨{c with supplementalCurrentOrFY1989 := true},[],if storm then c.property.damageDollars else 0,
    storm,storm,true,if q then 1989 else if storm then 1985 else 2024,
    if q then 1 else 2,true,true,if storm then ⟨1986,4,10⟩ else nextDisasterInstallment q c,
    75000,Parcel.dateFrom c.decision⟩

def supplementalOrdinance (a : LocalRelief) : Rule :=
  rule (supplementalLaw a) (supplementDelay a) (supplementDelay_agrees a) (propertyStatement a)

theorem flood_and_wildfire_supplemental :
    supplementDelay .storms1986 (propertyStatement .storms1986) =
      .ordinary ⟨true,75000,some ⟨1986,5,31⟩⟩ ∧
    supplementDelay .ordinary (propertyStatement .ordinary) = .ordinary ⟨true,75000,some ⟨2025,4,30⟩⟩ ∧
    supplementDelay .ordinary {propertyStatement .ordinary with countySupplementalDeferralOrdinance := false} =
      .ordinary ⟨true,0,none⟩ := by decide +kernel

theorem sunday_claim_and_continuing_damage :
    let q := propertyStatement .earthquake1989
    let c := propertyStatement .storms1986
    qualifiesSupplement .earthquake1989
      { q with claim := {q.claim with deferralFiledWithAssessor := some ⟨1989,12,11⟩} } ∧
    ¬qualifiesSupplement .earthquake1989
      { q with claim := {q.claim with deferralFiledWithAssessor := some ⟨1989,12,12⟩} } ∧
    qualifiesSupplement .storms1986
      { c with claim := { c.claim with property := {c.claim.property with lastDamaged := ⟨1986,3,1⟩} } } :=
    by decide +kernel

end TaxLaw.CheckCalifornia
