import TaxLaw.CheckCaliforniaStormBenefit
import TaxLaw.CheckCaliforniaCountyAid

namespace TaxLaw.CheckCalifornia
open Lean California StatutoryCheck StateProcedureLaw

structure DisasterCountyRecord where
  disaster : DeclaredDisaster
  proclaimedStormOrFlood : Bool
  ordinancePermitsSupplementalDeferrals : Bool
  deriving Repr, ToJson, FromJson

def countyBenefitCase (a : LocalRelief) : DisasterCountyRecord :=
  let f := propertyStatement a
  ⟨f.claim.disaster,f.proclaimedStormOrFlood,f.countySupplementalDeferralOrdinance⟩

def aidRegion (a : LocalRelief) (county : DisasterCountyRecord) (ord : Bool) : Bool :=
  reliefCounty a county.disaster county.proclaimedStormOrFlood &&
    (!ord || county.ordinancePermitsSupplementalDeferrals)

def entitledArea (a : LocalRelief) (county : DisasterCountyRecord) (ord : Bool) : Prop :=
  (ord → county.ordinancePermitsSupplementalDeferrals) ∧
  inReliefCounty a county.disaster county.proclaimedStormOrFlood

theorem aidRegion_agrees (a : LocalRelief) (county : DisasterCountyRecord) (ord : Bool) :
    aidRegion a county ord = true ↔ entitledArea a county ord := by
  simp [aidRegion,entitledArea,reliefCounty_agrees]; grind

structure DeferredEntry where
  property : DisasterParcel
  roll : DisasterRevenueRoll
  fiscalYearStart : Nat
  installmentDay : Date
  deferralSection : String
  assessedAmountDeferredCents : Nat
  supplementalClaimSubmitted : Option (Date × Nat)
  supplementalClaimCents : Nat
  deriving Repr, ToJson, FromJson

structure DeferredAccount where
  county : DisasterCountyRecord
  latestInstallmentDay : Date
  entries : List DeferredEntry
  deriving Repr, ToJson, FromJson

def supplementalSection : LocalRelief → String
  | .ordinary => "194.9"
  | .storms1986 => "191"
  | .earthquake1989 => "197.9"

def beforeFive (last : Date) (time : Date × Nat) : Bool :=
  time.1.valid && (time.1.stamp < last.stamp || (time.1 == last && time.2 ≤ 61200))

def claimedByCutoff (last : Date) (r : DeferredEntry) : Prop :=
  ∃ d t, r.supplementalClaimSubmitted = some (d,t) ∧ d.valid ∧
   ((d = last ∧ t ≤ 17*3600) ∨ d.stamp < last.stamp)

theorem cutoffClaim_agrees (last : Date) (r : DeferredEntry) :
    r.supplementalClaimSubmitted.any (beforeFive last) = true ↔ claimedByCutoff last r := by
  unfold claimedByCutoff
  cases r.supplementalClaimSubmitted with
  | none => simp
  | some time => cases time; simp [beforeFive]; grind

def deferredRevenue (a : LocalRelief) (sup : Bool) (x : DeferredAccount) (r : DeferredEntry) : Nat :=
  let county := x.county.disaster
  let timely := x.latestInstallmentDay
  if r.property.county != county.county || (!sup && r.installmentDay != timely) then 0
  else if sup then
    let submitted := r.supplementalClaimSubmitted.any (beforeFive timely)
    if submitted && r.roll == .supplemental && r.deferralSection == supplementalSection a
      then r.supplementalClaimCents else 0
  else
    let sec := if a == .ordinary then
        r.roll == .regularSecured && ["194.1","195.1"].contains r.deferralSection
      else a == .earthquake1989 && r.roll != .other && r.deferralSection == "197.1" && r.fiscalYearStart == 1989
    if sec && qualifiesAsDisasterParcel (a == .earthquake1989) county r.property
      then r.assessedAmountDeferredCents else 0

def certifiableDeferral (a : LocalRelief) (sup : Bool) (x : DeferredAccount) (r : DeferredEntry) (n : Nat) : Prop :=
  let same := x.county.disaster.county = r.property.county
  let submitted := sup ∧ same ∧ r.deferralSection = supplementalSection a ∧
    r.roll = .supplemental ∧ claimedByCutoff x.latestInstallmentDay r
  let effective := ¬sup ∧ r.installmentDay = x.latestInstallmentDay ∧ same ∧ entitledProperty (a == .earthquake1989) false x.county.disaster r.property ∧
    ((r.deferralSection ∈ ["194.1","195.1"] ∧ r.roll = .regularSecured ∧ a = .ordinary) ∨
      (a = .earthquake1989 ∧ r.fiscalYearStart = 1989 ∧ r.deferralSection = "197.1" ∧
       r.roll ∈ [DisasterRevenueRoll.supplemental,.regularSecured]))
  (submitted ∧ n = r.supplementalClaimCents) ∨ (effective ∧ n = r.assessedAmountDeferredCents) ∨
    (¬submitted ∧ ¬effective ∧ n = 0)

theorem deferredRevenue_agrees (a : LocalRelief) (sup : Bool) (x : DeferredAccount)
    (r : DeferredEntry) (n : Nat) : deferredRevenue a sup x r = n ↔ certifiableDeferral a sup x r n := by
  have hr : (r.roll ≠ .other ↔ r.roll ∈ [DisasterRevenueRoll.supplemental,.regularSecured]) := by
    cases r.roll <;> simp
  unfold deferredRevenue certifiableDeferral
  simp only [baseAsset,←hr,←asset_agrees,←cutoffClaim_agrees]
  cases sup <;> cases a <;> simp <;> grind

def reportDay (a : LocalRelief) (sup : Bool) (installment : Date) : Date :=
  match a with
  | .storms1986 => ⟨1986,5,1⟩
  | .earthquake1989 => ⟨1990,1,if sup then 31 else 15⟩
  | .ordinary => let day := if sup then 31 else 15
                 Parcel.following 1 day 5 day installment

def coveredInstallment (a : LocalRelief) (sup : Bool) (d : Date) : Bool :=
  match a with
  | .storms1986 => sup && d == ⟨1986,4,10⟩
  | .earthquake1989 => d == ⟨1989,12,10⟩
  | .ordinary => d.valid && (d.month == 4 || d.month == 12) && d.day == 10

def scheduledReturn (a : LocalRelief) (sup : Bool) (d byDate : Date) : Prop :=
  let day := if sup then 31 else 15
  (a = .storms1986 ∧ sup ∧ d = ⟨1986,4,10⟩ ∧ byDate = ⟨1986,5,1⟩) ∨
  (a = .earthquake1989 ∧ d = ⟨1989,12,10⟩ ∧ byDate = ⟨1990,1,day⟩) ∨
  (a = .ordinary ∧ d.valid ∧ d.day = 10 ∧
    ((d.month = 4 ∧ byDate = ⟨d.year,5,day⟩) ∨ (d.month = 12 ∧ byDate = ⟨d.year+1,1,day⟩)))

theorem scheduledReturn_agrees (a : LocalRelief) (sup : Bool) (d t : Date) :
    (coveredInstallment a sup d ∧ reportDay a sup d = t) ↔ scheduledReturn a sup d t := by
  cases a <;> cases sup <;> simp [coveredInstallment,reportDay,scheduledReturn,Parcel.following,Date.stamp] <;> grind

def deferralReportRun (a : LocalRelief) (sup : Bool) (x : DeferredAccount) : Outcome (Date × Nat) :=
  ordinaryWhen (aidRegion a x.county sup && coveredInstallment a sup x.latestInstallmentDay)
    (reportDay a sup x.latestInstallmentDay,(x.entries.map (deferredRevenue a sup x)).sum)

def deferralReportLaw (a : LocalRelief) (sup : Bool) (x : DeferredAccount) : Outcome (Date × Nat) → Prop
  | .ordinary r => entitledArea a x.county sup ∧ scheduledReturn a sup x.latestInstallmentDay r.1 ∧
                     creditedEntries (certifiableDeferral a sup x) x.entries r.2
  | .outside => ¬(entitledArea a x.county sup ∧ ∃ d, scheduledReturn a sup x.latestInstallmentDay d)
  | _ => False

theorem deferralReport_agrees (a : LocalRelief) (sup : Bool) (x : DeferredAccount) (y : Outcome (Date × Nat)) :
    deferralReportRun a sup x = y ↔ deferralReportLaw a sup x y := by
  unfold deferralReportRun deferralReportLaw ordinaryWhen
  simp only [← aidRegion_agrees, ← scheduledReturn_agrees,← sumEntries_agree (deferredRevenue_agrees a sup x)]
  cases y <;> simp <;> grind

def filingExample (a : LocalRelief) (sup : Bool) : DeferredAccount :=
  let x := propertyStatement a
  let sectionId := if sup then supplementalSection a else if a == .ordinary then "194.1" else "197.1"
  let due := x.originalDueDelinquent
  let roll := if sup then DisasterRevenueRoll.supplemental else .regularSecured
  let e : DeferredEntry := ⟨x.claim.property,roll,x.fiscalYearStart,due,sectionId,75000,some (due,61200),75000⟩
  ⟨countyBenefitCase a,due,[e]⟩

def certifyInstallments (a : LocalRelief) (sup : Bool) : Rule :=
  rule (deferralReportLaw a sup) (deferralReportRun a sup) (deferralReport_agrees a sup) (filingExample a sup)

theorem supplemental_window_and_regular :
    let x := filingExample .ordinary true
    deferralReportRun .ordinary true x = .ordinary (⟨2025,5,31⟩,75000) ∧
    deferralReportRun .ordinary true {x with
      entries := x.entries.map (fun r => {r with installmentDay := ⟨2025,4,30⟩})} =
        .ordinary (⟨2025,5,31⟩,75000) ∧
    deferralReportRun .ordinary true {x with
      entries := x.entries.map (fun r => {r with supplementalClaimSubmitted := some (x.latestInstallmentDay,61201)})} =
        .ordinary (⟨2025,5,31⟩,0) ∧
    deferralReportRun .ordinary false (filingExample .ordinary false) = .ordinary (⟨2025,5,15⟩,75000) := by
  decide +kernel

end TaxLaw.CheckCalifornia
