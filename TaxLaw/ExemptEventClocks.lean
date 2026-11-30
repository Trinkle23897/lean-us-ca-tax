import TaxLaw.FoundationStatusTax

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw California
open CharityDuty (Event Taxable Process Remedy Charges)

/-- Calendar-year participants. Dates are actual mailings, assessments
    and completed corrections. The open-year amounts are through asOf. -/
structure EventClock where
  occurred : Date
  asOf : Date
  firstNotice : Option Date := none
  firstAssessment : Option Date := none
  secondNotice : Option Date := none
  cure : Option Date := none
  additionalCorrectionDays : Nat := 0
  process : Process := .proposed
  acceptedReasonableCause : Bool := false
  acceptedPoliticalStandard : Bool := false
  managerParticipatedKnowingly : Bool := false
  managerReasonableAndNonwillful : Bool := false
  managerRefused : Bool := false
  deriving Repr, ToJson, FromJson

def EventClock.observed (a : EventClock) (d : Option Date) :=
  d.filter (fun t => t.stamp≤a.asOf.stamp)

def EventClock.firstClose (a : EventClock) :=
  (a.observed a.firstNotice).bind (fun d =>
    let b := (a.observed a.firstAssessment).getD d
    some (if d.stamp≤b.stamp then d else b)) <|> a.observed a.firstAssessment

def EventClock.taxableThrough (a : EventClock) (correctionEndsPeriod : Bool) :=
  let b := a.firstClose.getD a.asOf
  let whenCorrected := (a.observed a.cure).getD b
  if correctionEndsPeriod && whenCorrected.stamp<b.stamp then whenCorrected else b

def EventClock.facts (a : EventClock) (e : Event) (initial additional : Nat)
    (realCorrection : Bool) : Option Taxable := do
  let rate ← CharityDuty.scale e
  guard (a.occurred.valid && a.asOf.valid && a.occurred.stamp≤a.asOf.stamp &&
    [a.firstNotice,a.firstAssessment,a.secondNotice,a.cure].all
      (fun q => q.all (fun d => d.valid && d.stamp≥a.occurred.stamp)))
  let close := a.firstClose
  let done := if realCorrection then a.observed a.cure else none
  let endOnCure := rate.annual && e != .undistributed && realCorrection
  let years := if rate.annual then (a.taxableThrough endOnCure).year+1-a.occurred.year else 1
  let late := close.any (fun d => done.all (fun c => c.stamp>d.stamp))
  let elapsed := fun d : Date => Home.ordinal d-Home.ordinal a.occurred
  let remedy : Remedy :=
    ⟨(a.observed a.secondNotice).map elapsed,a.additionalCorrectionDays,done.map elapsed,
      a.acceptedReasonableCause,a.acceptedPoliticalStandard⟩
  return ⟨e,List.replicate years initial,additional,late,a.managerParticipatedKnowingly,
    a.managerReasonableAndNonwillful,a.managerRefused,remedy,a.process,true⟩

def chargeRow (r : Option Charges) (f : Charges → Nat) :=
  ratioIf r.isSome ((r.map f).getD 0 : Nat) 100

def twoTierRows (r : Option Charges) : TradeRows :=
  [[chargeRow r (·.firstCents)],[chargeRow r (·.firstManagersCents)],
   [chargeRow r (·.secondCents)],[chargeRow r (·.secondManagersCents)]]

def managerLimitRows (r : Option Charges) (e : Event) : TradeRows :=
  let f := CharityDuty.scale e
  let cap := fun n : Option Nat => valueIf (r.isSome && n.isSome) (n.getD 0 : Nat)
  [[chargeRow r (·.managersRemainingCents)],[traceIf r.isSome "Joint and several for the same liability"],
   [cap (f.bind (·.capFirst)),cap (f.bind (·.capSecond))]]

def eventDateRow (d : Option Date) := dateIf d.isSome (d.getD ⟨0,0,0⟩)

def taxablePeriodRows (c : EventClock) (endsOnCorrection : Bool) : TradeRows :=
  [[dateIf true c.occurred,dateIf true (c.taxableThrough endsOnCorrection)],
   [eventDateRow (c.observed c.firstNotice)],[eventDateRow (c.observed c.firstAssessment)]]

def foundationClock : EventClock := {
  occurred := ⟨2025,12,15⟩,asOf := ⟨2026,7,10⟩,firstNotice := some ⟨2026,3,1⟩,
  secondNotice := some ⟨2026,3,1⟩,cure := some ⟨2026,6,15⟩,additionalCorrectionDays := 90,
  process := .assessed,managerParticipatedKnowingly := true,managerRefused := true}

end TaxLaw.BusinessCreditsLaw
