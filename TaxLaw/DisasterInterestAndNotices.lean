import TaxLaw.RequestInterestAbatement
import TaxLaw.DeficiencySuspensions
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)

inductive EmergencyDeclaration where
  | president (warrantsFederalDisasterAssistance : Bool)
  | governor (stateOfEmergency californiaCountyOrCity : Bool)
  | other
  deriving Repr, DecidableEq, ToJson, FromJson
def declaredForRelief : EmergencyDeclaration → Bool
  | .president true | .governor true true => true
  | _ => false
inductive DisasterExtension where
  | s18572 | s18567a | s18567c | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure DisasterInterestDay where
  request : RequestedAbatement
  declaration : EmergencyDeclaration
  locatedInArea : Bool
  incurredLoss : Bool
  filingExtension : DisasterExtension
  paymentExtension : DisasterExtension
  commonExtensionPeriod : Option PendingPeriod
  failureToFileAndPayPenaltiesWaived : Bool
  interestOnExtendedTax : Bool
  interestOnPaymentOfTax : Bool
  requestedInWriting : Bool
  ftbMailDelayedByEmergency : Bool
  correspondenceRequiresResponse : Bool
  deriving Repr, ToJson, FromJson
def mandatoryEmergencyStop (x : DisasterInterestDay) :=
  let authority := [DisasterExtension.s18572,.s18567a].contains x.filingExtension &&
    [DisasterExtension.s18572,.s18567c].contains x.paymentExtension
  x.commonExtensionPeriod.filter (fun p => validPendingPeriod p && authority &&
    declaredForRelief x.declaration && x.locatedInArea && x.incurredLoss &&
    x.failureToFileAndPayPenaltiesWaived && x.interestOnExtendedTax)
def mustAbateEmergency (x : DisasterInterestDay) :=
  let d := x.request.interest.accrued
  d.valid && (mandatoryEmergencyStop x).any (fun period => proceedingPending period d)
def disasterClaim (x : DisasterInterestDay) :=
  x.request.requested.year ≥ 2013 && x.requestedInWriting && abatementSubmission x.request
def discretionaryEmergencyAmount (x : DisasterInterestDay) :=
  let i := x.request.interest
  let tax := match i.ground with
    | .deficiency .. | .delayedPayment19033 .. => true
    | _ => x.interestOnPaymentOfTax
  if tax && declaredForRelief x.declaration && x.ftbMailDelayedByEmergency &&
    x.correspondenceRequiresResponse && i.errorOrDelayOn.valid &&
    i.errorOrDelayOn.stamp ≤ i.accrued.stamp && disasterClaim x && !mustAbateEmergency x
  then min i.accruedCents i.attributableCents else 0
theorem emergency_abatement_never_duplicates (x : DisasterInterestDay) :
    (if mustAbateEmergency x then x.request.interest.accruedCents else 0) +
     discretionaryEmergencyAmount x ≤ x.request.interest.accruedCents := by
  unfold discretionaryEmergencyAmount
  by_cases h : mustAbateEmergency x
  · simp [h]
  · simp [h]
    grind
def incomeEmergencyRows (src : String) (x : DisasterInterestDay) : Plan Effect :=
  let r := x.request
  let mandatory := mustAbateEmergency x
  let proceeds := disasterClaim x
  let allows := discretionaryEmergencyAmount x
  let denied := r.deniedCents > 0 && (abatementDecision r r.asOf).isSome
  let independent := proceeds && r.path == .independent
  let appeal := proceeds && appealUnderAbatementLaw r
  let silence := r.independentAppeal.any (abatementDeemedDenied r)
  let last := abatementLastDay r
  let dueDay (paid : Bool) :=
    [clause (independent && denied && paid == r.paid) False (Effect.days (if paid then 90 else 30)),
     clause (independent && last.isSome && paid == r.paid) False (.deadline (last.getD r.asOf))]
  ⟨src,[
    [clause mandatory False (.instruction "FTB must abate all Article 6 interest on this tax for this day of the extension."),
     clause mandatory False (.cents r.interest.accruedCents)],
    [clause (allows > 0) False (.instruction "On written request FTB may abate up to the interest attributable to the emergency-related delay in mailing correspondence requiring a response."),
     clause (allows > 0) False (.cents allows)],
    directRow (independent && denied) "The mailed denial may be appealed separately.",
    dueDay false, dueDay true,
    [clause appeal False (.instruction "The board has jurisdiction to review for abuse of discretion."),
     clause (appeal && r.adjudicatedAbuseOfDiscretion) False (.instruction "The board may order abatement."),
     clause (appeal && r.adjudicatedAbuseOfDiscretion) False
       (.cents (if silence then allows else min r.deniedCents allows))],
    [clause independent False (.deadline (Procedure.months r.requested 6)),
     clause (independent && (silence || abatementDeemedDenied r r.asOf)) False
       (.instruction "Treat six months without a mailed determination as a denial that may be appealed.")],
    [clause (proceeds && !independent) False (.instruction "Request made in prescribed form with the §19041 protest or §19045 appeal."),
     clause (proceeds && denialJoinsAppeal r) False (.instruction "Denial is part of the underlying deficiency appeal."),
     clause (r.requested.year ≥ 2013 && preFinalRequestBar r) False (.instruction "An appeal followed by §19048 finality bars a later request for this pre-final interest."),
     clause (proceeds && (priorFinalDecision r).isSome) False (.instruction "Limit this later request to post-final interest.")],
    directRow (r.requested.valid && r.requested.year ≥ 2013) "Subdivision (b) applies to requests from January 1, 2013.",
    directRow (x.declaration == .president true)
      "The President determined the area warrants federal assistance under the Disaster Relief and Emergency Assistance Act."]⟩
structure IndividualInterestNotice where
  individual : Bool
  issued : Date
  includesRequiredPartInterest : Bool
  statesSection : Bool
  describesMethod : Bool
  computationRequested : Bool
  computationProvided : Bool
  deriving Repr, ToJson, FromJson
def noticeInformationRows (src : String) (q : IndividualInterestNotice) : Plan Effect :=
  let active := q.issued.valid && q.issued.year ≥ 2002
  let duty := active && q.individual && q.includesRequiredPartInterest
  ⟨src,[
    [clause duty False (.instruction "Include the imposing section and a description of the calculation in this notice."),
     clause (duty && q.computationRequested) False (.instruction "Also furnish the computation on request."),
     clause (duty && (!q.statesSection || !q.describesMethod ||
       (q.computationRequested && !q.computationProvided))) False (.instruction "Interest information is incomplete.")],
    directRow active "Notice issued after December 31, 2001."]⟩
def emergencyMailDay : DisasterInterestDay :=
  let i := {IRSabatementAppeal.interest with
    accrued := ⟨2024,5,9⟩, errorOrDelayOn := ⟨2024,4,1⟩, accruedCents := 145,
    attributableCents := 133, ground := .deficiency false false false}
  let r := {IRSabatementAppeal with interest := i}
  ⟨r,.governor true true,true,false,.s18567a,.s18572,
    some ⟨⟨2024,4,1⟩,some ⟨2024,6,15⟩⟩,true,true,false,true,true,true⟩
theorem loss_required_only_for_extension :
    let x := emergencyMailDay
    !mustAbateEmergency x ∧ discretionaryEmergencyAmount x = 133 ∧
    mustAbateEmergency {x with incurredLoss := true,requestedInWriting := false} ∧
    discretionaryEmergencyAmount {x with correspondenceRequiresResponse := false} = 0 ∧
    claimAt (decidePlan (incomeEmergencyRows "19109" x)) 5 2 = some (.enacted (.cents 120)) :=
    by decide +kernel
end TaxLaw.StateProcedureLaw
