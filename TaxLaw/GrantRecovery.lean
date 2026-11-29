import TaxLaw.CountyDocuments
import TaxLaw.ReleaseClocks
namespace TaxLaw.Weather
open SourceReading Procedure Merchants Lean
/- The event range refers to the disaster or specified proclamation in
   the statute, not a date on which a resident requests assistance. -/
structure Window where
  event : String
  fiscalStart : Nat
  places : List String
  fromStamp : Nat
  toStamp : Nat
structure Aid where
  estimateSection : String
  eligible : List Window
  estimateBy : Nat
  asapIfAfter : Bool
  absoluteLimit : Option Nat
  collegeExclusion : Bool
  reconcileBy : Nat
  asapIfRemitAfter : Bool
structure Finding where
  eventAsSpecified : String
  triggeringDate : Date
  location : String
  fiscalStart : Nat
  eligibleCountyAndProclamationAndSection170ReliefEstablished : Bool
  deriving Repr, ToJson, FromJson
def same (x : Finding) (p : Window) :=
  x.fiscalStart == p.fiscalStart && (p.places.isEmpty || p.places.contains x.location) &&
  x.eventAsSpecified == p.event && x.triggeringDate.stamp ≥ p.fromStamp &&
  x.triggeringDate.stamp ≤ p.toStamp
def allowed (a : Aid) (x : Finding) :=
  x.eligibleCountyAndProclamationAndSection170ReliefEstablished && x.triggeringDate.valid && a.eligible.any (same x)
theorem annual_limit (a : Aid) (stop : Nat) (past : ∀ r ∈ a.eligible, r.fiscalStart < stop)
    (x : Finding) (future : stop ≤ x.fiscalStart) : allowed a x = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  simp only [allowed,Bool.and_eq_true,List.any_eq_true] at h
  obtain ⟨r,inRange,h⟩ := h.2
  have := past r inRange
  simp [same] at h
  omega
structure Rolls where
  other : Nat
  basicOnlySchool : Nat
  nonBasicSchool : Nat
  countyEducation : Nat
  college : Nat
  deriving Repr, ToJson, FromJson
def fundable (a : Aid) (r : Rolls) :=
  r.other + r.basicOnlySchool + (if a.collegeExclusion then 0 else r.college)
structure Reconcile where
  actor : Finding
  estimatedReductionBothRolls : Rolls
  verifiedEstimate : Nat
  auditorCertifiedAndFinanceVerifiedOn : Option Date
  controllerReceivedOn : Option Date
  nonworkingHolidays : List Date
  priorAllocation : Nat
  actualReductionBothRolls : Rolls
  deriving Repr, ToJson, FromJson
structure Transfers where
  certifyByStamp : Nat
  certifyAsapThereafterPermitted : Bool
  outerStamp : Option Nat
  certifyReduction : Nat
  financeCertificationDue : Option Date
  controllerAllocationDue : Option Date
  allocationIfVerified : Option Nat
  finalDueStamp : Nat
  remitAsapThereafterPermitted : Bool
  eligibleLoss : Nat
  generalFundReceives : Nat
  countyReceivesFurther : Nat
  deriving Repr,ToJson,DecidableEq
def transfer (a : Aid) (x : Reconcile) : Transfers :=
  let loss := fundable a x.actualReductionBothRolls
  ⟨a.estimateBy,a.asapIfAfter,a.absoluteLimit,fundable a x.estimatedReductionBothRolls,
   x.auditorCertifiedAndFinanceVerifiedOn.map (California.Statute.plusDays 30),
   x.controllerReceivedOn.bind (fun d => TraderRights.businessAfter d 10 x.nonworkingHolidays),
   x.auditorCertifiedAndFinanceVerifiedOn.map (fun _ => x.verifiedEstimate),
   a.reconcileBy,a.asapIfRemitAfter,loss,x.priorAllocation-loss,loss-x.priorAllocation⟩
theorem conservation (a : Aid) (x : Reconcile) :
    x.priorAllocation + (transfer a x).countyReceivesFurther =
      (transfer a x).eligibleLoss + (transfer a x).generalFundReceives ∧
    ((transfer a x).countyReceivesFurther = 0 ∨ (transfer a x).generalFundReceives = 0) := by
  simp only [transfer]
  omega
def estimateRule (a : Aid) :=
  direct (fun x : Reconcile => allowed a x.actor) (fun x =>
    (a.estimateBy,a.asapIfAfter,a.absoluteLimit,fundable a x.estimatedReductionBothRolls))
def allocateRule (a : Aid) :=
  direct (fun x : Reconcile => allowed a x.actor && x.auditorCertifiedAndFinanceVerifiedOn.isSome)
    (fun x => ((transfer a x).financeCertificationDue,(transfer a x).controllerAllocationDue,x.verifiedEstimate))
def recoverRule (a : Aid) :=
  direct (fun x : Reconcile => allowed a x.actor)
    (fun x => (a.reconcileBy,a.asapIfRemitAfter,(transfer a x).generalFundReceives,(transfer a x).countyReceivesFurther))
end TaxLaw.Weather
