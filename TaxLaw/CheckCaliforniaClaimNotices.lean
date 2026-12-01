import TaxLaw.CheckCaliforniaRefundDelay

namespace TaxLaw.CheckCalifornia
open Lean California StatutoryCheck

structure CourtSite where
  competent : Bool
  inCalifornia : Bool
  county : String
  agOfficeInSameCityOrConsolidatedCityCounty : Bool
  agOfficeInSameCounty : Bool
  deriving Repr, ToJson, FromJson

def atCourt (p : Account) (c : CourtSite) : Bool :=
  let site :=
    if p == .insurance then c.agOfficeInSameCounty
    else if p == .cigarettes then c.agOfficeInSameCityOrConsolidatedCityCounty || c.agOfficeInSameCounty
    else if [Account.sales,.energy,.emergencyPhone,.privateRail,.timber].contains p then
      c.agOfficeInSameCityOrConsolidatedCityCounty
    else c.county == "Sacramento"
  c.inCalifornia && c.competent && site

def courtLocation (p : Account) (c : CourtSite) : Prop :=
  c.competent ∧ c.inCalifornia ∧
    ((c.agOfficeInSameCityOrConsolidatedCityCounty ∧
        p ∈ [Account.privateRail,.timber,.energy,.emergencyPhone,.sales,.cigarettes]) ∨
     (c.agOfficeInSameCounty ∧ (p = .insurance ∨ p = .cigarettes)) ∨
     (p ∉ [Account.sales,.privateRail,.timber,.energy,.emergencyPhone,.insurance,.cigarettes] ∧
       c.county = "Sacramento"))

theorem atCourt_agrees (p : Account) (c : CourtSite) :
    atCourt p c = true ↔ courtLocation p c := by
  simp [atCourt,courtLocation]; grind

structure NoticedClaim where
  claim : SuitClaim
  /-- Notice of action from the proper authority, mailed before the step. -/
  mailing : Date
  disallowedCents : Nat
  step : SuitPosition
  court : CourtSite
  stepDate : Date
  /-- Filings for the same claim under this article. Distinguish the
      pre-mailing filings even on a day that includes both events. -/
  actionsBeforeMailing : List Date
  actionsAfterMailing : List Date
  courtHolidays : List Date
  deriving Repr, ToJson, FromJson

def timelyProceeding (x : NoticedClaim) (last : Date) : Bool :=
  let filedBefore := x.claim.filed.any fun filed => x.actionsBeforeMailing.any fun d =>
    (Procedure.months filed 6).stamp < d.stamp && d.stamp ≤ x.mailing.stamp
  filedBefore || x.actionsAfterMailing.any (fun d => x.mailing.stamp ≤ d.stamp && d.stamp ≤ last.stamp)

def missedBothPeriods (x : NoticedClaim) (last : Date) : Prop :=
  (∀ filed d, x.claim.filed = some filed → d ∈ x.actionsBeforeMailing → d.stamp ≤ x.mailing.stamp →
    d.stamp ≤ (Procedure.months filed 6).stamp) ∧
  (∀ d ∈ x.actionsAfterMailing, d.stamp < x.mailing.stamp ∨ last.stamp < d.stamp)

theorem missed_agrees (x : NoticedClaim) (last : Date) :
    timelyProceeding x last = false ↔ missedBothPeriods x last := by
  unfold timelyProceeding missedBothPeriods
  cases x.claim.filed <;> simp <;> grind

def suitDeadline (x : NoticedClaim) := Returns.following (Statute.plusDays 90 x.mailing) x.courtHolidays

def usableNotice (x : NoticedClaim) : Bool :=
  x.mailing.valid && claimDates x.claim && x.stepDate.valid &&
    x.claim.filed.any (fun d => d.stamp ≤ x.mailing.stamp) &&
    x.mailing.stamp ≤ x.stepDate.stamp &&
    (x.actionsBeforeMailing ++ x.actionsAfterMailing).all Date.valid && (suitDeadline x).isSome

def noticeEvidence (x : NoticedClaim) : Prop :=
  x.stepDate.valid ∧ x.mailing.valid ∧ validDocket x.claim ∧ x.stepDate.stamp ≥ x.mailing.stamp ∧
  (∃ d, x.claim.filed = some d ∧ d.stamp ≤ x.mailing.stamp) ∧
  (∀ d ∈ x.actionsBeforeMailing ++ x.actionsAfterMailing, d.valid) ∧ ∃ d, suitDeadline x = some d

theorem noticeEvidence_agrees (x : NoticedClaim) : usableNotice x = true ↔ noticeEvidence x := by
  unfold usableNotice noticeEvidence
  cases x.claim.filed <;> simp [claimDates_agrees,Option.isSome_iff_exists]; grind

inductive CourtClaimWaiver where
  | noWaiverUnderThisSection | demandConcerningOverpayment | anyDemandOnAllegedClaim
  deriving Repr, DecidableEq, ToJson

inductive NoticeSuitEffect where
  | proposedSuit (lastDay : Date) (mayBring : Bool) (ifBroughtAGMustDefend : Bool) (waiver : CourtClaimWaiver)
  | lapseOnly (waiver : CourtClaimWaiver)
  deriving Repr, DecidableEq, ToJson

def waivedDemand (p : Account) (separate : Bool) (x : NoticedClaim) (last : Date) : CourtClaimWaiver :=
  if (separate || p == .timber || p == .sales) &&
      x.stepDate.stamp > last.stamp && !timelyProceeding x last then
    if p == .motorFuel then .anyDemandOnAllegedClaim else .demandConcerningOverpayment
  else .noWaiverUnderThisSection

def waiverScope (p : Account) (separate : Bool) (x : NoticedClaim) (d : Date) (w : CourtClaimWaiver) : Prop :=
  let lost := missedBothPeriods x d ∧ (p = .sales ∨ p = .timber ∨ separate) ∧ d.stamp < x.stepDate.stamp
  match w with
  | .noWaiverUnderThisSection => ¬lost
  | .demandConcerningOverpayment => lost ∧ p ≠ .motorFuel
  | .anyDemandOnAllegedClaim => lost ∧ p = .motorFuel

theorem waiverScope_agrees (p : Account) (separate : Bool) (x : NoticedClaim) (d : Date) (w : CourtClaimWaiver) :
    waivedDemand p separate x d = w ↔ waiverScope p separate x d w := by
  cases w <;> simp [waivedDemand,waiverScope,← missed_agrees] <;> grind

def ninetyRun (p : Account) (separate : Bool) (x : NoticedClaim) : Outcome NoticeSuitEffect :=
  let last := (suitDeadline x).getD x.mailing
  let authorized := refundPaper p x.claim x.mailing && x.stepDate.stamp ≤ last.stamp &&
    withinClaim p x.claim.article x.claim.individualGrounds x.disallowedCents x.claim.paymentRecord x.step && atCourt p x.court
  let lost := waivedDemand p separate x last
  recordWhen (x.stepDate.year == 2025 && p == x.claim.form.account && x.disallowedCents > 0 &&
    allowedOrigin p x.claim.article)
    (usableNotice x) "Notice, filing dates and court calendar"
    (if separate then .lapseOnly lost else .proposedSuit last authorized (p == .insurance && authorized) lost)

def ninetyLaw (p : Account) (separate : Bool) (x : NoticedClaim) : Outcome NoticeSuitEffect → Prop :=
  recordLaw (p = x.claim.form.account ∧ x.disallowedCents ≠ 0 ∧ x.stepDate.year = 2025 ∧
    originRequirement p x.claim.article)
    (noticeEvidence x) "Notice, filing dates and court calendar" fun e =>
      let last := (suitDeadline x).getD x.mailing
      match e with
      | .lapseOnly w => separate ∧ waiverScope p separate x last w
      | .proposedSuit d allowed defended w => ¬separate ∧ d = last ∧
          (allowed ↔ courtLocation p x.court ∧ administrativeClaim p x.claim x.mailing ∧
             originalGrounds p x.claim.article x.claim.individualGrounds x.disallowedCents x.claim.paymentRecord x.step ∧
             x.stepDate.stamp ≤ d.stamp) ∧
          (defended ↔ allowed ∧ p = .insurance) ∧ waiverScope p separate x d w

theorem ninety_agrees (p : Account) (s : Bool) (x : NoticedClaim) (y : Outcome NoticeSuitEffect) :
    ninetyRun p s x = y ↔ ninetyLaw p s x y := by
  apply record_agrees
  · simp [origin_agrees]; grind
  · exact noticeEvidence_agrees x
  · intro e
    cases s <;> cases e <;>
      simp [← waiverScope_agrees,← atCourt_agrees,← refundPaper_agrees,← withinClaim_agrees] <;> grind

def refundDenied (p : Account) : NoticedClaim :=
  let c := sampleSuitClaim p
  ⟨c,⟨2025,7,31⟩,8000,⟨c.paymentRecord,1,1,refundAuthority p c.article,c.individualGrounds,2100⟩,
    ⟨true,true,"Sacramento",true,true⟩,⟨2025,10,29⟩,[],[],[]⟩

def claimMailing (p : Account) (separate : Bool) : Rule :=
  rule (ninetyLaw p separate) (ninetyRun p separate) (ninety_agrees p separate) (refundDenied p)

theorem missed_action_and_suit_during_silence :
    let x := {refundDenied .sales with stepDate := ⟨2025,10,30⟩}
    ninetyRun .sales false x =
      .ordinary (.proposedSuit ⟨2025,10,29⟩ false false .demandConcerningOverpayment) ∧
    ninetyRun .sales false {x with actionsBeforeMailing := [⟨2025,7,15⟩]} =
      .ordinary (.proposedSuit ⟨2025,10,29⟩ false false .noWaiverUnderThisSection) ∧
    ninetyRun .insurance false (refundDenied .insurance) =
      .ordinary (.proposedSuit ⟨2025,10,29⟩ true true .noWaiverUnderThisSection) := by decide +kernel

end TaxLaw.CheckCalifornia
