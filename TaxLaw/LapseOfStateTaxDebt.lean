import TaxLaw.CreationOfStateLiens
import TaxLaw.FranchisePaymentPlans
import TaxLaw.RelatedAssessmentLimits
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

inductive FTBCollectionAuthority where
  | own | article5_5 | article7 | otherAsFinalPitDebt | restitution19722
  deriving Repr, DecidableEq, ToJson, FromJson
structure CollectibleAssessment where
  authority : FTBCollectionAuthority
  debt : LienDebt
  -- None for an independently assessed liability without a taxable year.
  taxableYear : Option Nat
  penalty19777_5 : Bool
  deriving Repr, ToJson, FromJson
def ownTaxLiability (x : CollectibleAssessment) :=
  x.authority == .own && coveredFranchisePart x.debt.part
def collectionAnchor (x : CollectibleAssessment) :=
  (eventForLien "19221" ["19081","19082"] x.debt).map Prod.snd
def commonCollectionYear (x y : CollectibleAssessment) :=
  ownTaxLiability x && ownTaxLiability y && !x.penalty19777_5 && !y.penalty19777_5 &&
    x.taxableYear.isSome && x.taxableYear == y.taxableYear

inductive CollectionSuspension where
  | bankruptcy (prohibited : PendingPeriod)
  | installment (account : InstallmentAccount)
  | combat18571 (postponed : PendingPeriod)
  | disasterOrAttack18572 (postponed : PendingPeriod)
  | otherLaw (affected : PendingPeriod) (alsoBarsCollection : Bool)
  deriving Repr, ToJson, FromJson
structure CollectionStay where
  againstJointDebtor : Bool
  cause : CollectionSuspension
  deriving Repr, ToJson, FromJson
def usableCollectionStay (today : Date) : CollectionSuspension → Bool
  | .installment q => validPlanDates q && q.today == today
  | .bankruptcy p | .combat18571 p | .disasterOrAttack18572 p | .otherLaw p _ => validPendingPeriod p
def collectingStayed (today : Date) : CollectionSuspension → Bool
  | .bankruptcy p | .combat18571 p | .disasterOrAttack18572 p | .otherLaw p true => proceedingPending p today
  | _ => false
def taxCollectionStops (day : Date) : CollectionSuspension → List StopInterval
  | .bankruptcy p =>
    let last := p.last.filter (fun d => d.stamp ≤ day.stamp)
    let tailDays := last.map (fun d => civilDay (Procedure.months d 6) - civilDay d)
    (suspensionUntil p (tailDays.getD 0) day).toList
  | .installment q => installmentStops q
  | .combat18571 p | .disasterOrAttack18572 p | .otherLaw p _ =>
    (suspensionUntil p 0 day).toList

inductive StateRecoveryFiling where
  | ordinary19371 (action : FranchiseSuit)
  | other19375 (action : CollectionSuit) (courtCompetent : Bool) (independentLastDay : Date)
  | probateClaim (filed : Date)
  deriving Repr, ToJson, FromJson
def StateRecoveryFiling.filed : StateRecoveryFiling → Date
  | .ordinary19371 a => a.facts.suit
  | .other19375 a .. => a.suit
  | .probateClaim d => d
structure JudgmentExtension where
  filing : StateRecoveryFiling
  satisfied : Option Date
  unenforceable : Option Date
  deriving Repr, ToJson, FromJson
structure IncomeCollectionStatus where
  today : Date
  target : CollectibleAssessment
  otherDebtsOfTaxpayer : List CollectibleAssessment
  jointAndSeveral : Bool
  stays : List CollectionStay
  actionsOnTarget : List JudgmentExtension
  receivedTodayCents : Nat
  article6InterestOnTargetTaxCents : Nat
  deriving Repr, ToJson, FromJson
def relevantStays (q : IncomeCollectionStatus) :=
  q.stays.filter (fun x => !x.againstJointDebtor || q.jointAndSeveral)
def debtCollectionStops (q : IncomeCollectionStatus) :=
  (relevantStays q).flatMap (fun x => taxCollectionStops q.today x.cause)
def usableRecoveryFiling (x : JudgmentExtension) :=
  let start := x.filing.filed
  start.valid && [x.satisfied,x.unenforceable].all (fun t => t.all (fun d => d.valid && start.stamp ≤ d.stamp))
def assessmentWindow (q : IncomeCollectionStatus) (started : Date) :=
  -- The clock begins with the due-and-payable date (§19221). Align
  -- with the existing interstate collection clock, including a stay
  -- already in force on that date.
  let nominal := Procedure.months started 240
  let stops := runSuspensions (civilDay started) (civilDay nominal) (debtCollectionStops q)
  if stops.unresolved then Remedy.Expiry.awaitsInformation
  else Remedy.Expiry.finite (California.Statute.plusDays (stops.last - civilDay nominal) nominal)
def withinCollectionWindow (q : IncomeCollectionStatus) (started today : Date) :=
  started.stamp ≤ today.stamp &&
    (today.stamp < 20060701 || periodStillOpen today (assessmentWindow q started))
def filingExtends (q : IncomeCollectionStatus) : StateRecoveryFiling → Bool
  | .probateClaim _ => true
  | .other19375 action competent last =>
      dueForSuit action && competent && suitAmount action > 0 && last.valid && action.suit.stamp ≤ last.stamp
  | .ordinary19371 s =>
    let p := s.determination
    let day := s.facts.suit
    let stays := (relevantStays q).flatMap fun x =>
      match x.cause with | .installment plan => installmentStops plan | _ => []
    let adjusted := stayedLimit p (Procedure.months p 120) stays
    coveredFranchisePart s.part && s.assessed.valid && s.assessed.stamp ≤ day.stamp &&
      dueForSuit s.facts && suitAmount s.facts > 0 &&
      (canSueForFTB s || (newPeriod s && p.valid && p.stamp ≤ day.stamp && periodStillOpen day adjusted) ||
        (!newPeriod s && s.preAmendmentLimitationEnd.any (fun d => d.valid && day.stamp ≤ d.stamp)))
def openJudgment (q : IncomeCollectionStatus) (start day : Date) :=
  q.actionsOnTarget.any (fun x => x.filing.filed.stamp ≤ day.stamp &&
    withinCollectionWindow q start x.filing.filed && filingExtends q x.filing &&
    !exercisedBy day x.satisfied && !exercisedBy day x.unenforceable)
def insertAnchor (x : Date) : List Date → List Date
  | [] => [x]
  | y::ys => if x.stamp ≤ y.stamp then x::y::ys else y::insertAnchor x ys
-- A new year-associated liability can advance an open clock. Actions
-- already filed within it retain their independent §19255(b) effect.
def applicableAnchors (q : IncomeCollectionStatus) : Option (List Date) := do
  guard (q.today.valid && ownTaxLiability q.target &&
    (relevantStays q).all (fun x => usableCollectionStay q.today x.cause) &&
    q.actionsOnTarget.all usableRecoveryFiling)
  let initial ← collectionAnchor q.target
  guard (initial.stamp ≤ q.today.stamp)
  let events ← (q.otherDebtsOfTaxpayer.filter (commonCollectionYear q.target)).mapM collectionAnchor
  let sorted := (events.filter (fun d => initial.stamp < d.stamp && d.stamp ≤ q.today.stamp)).foldr insertAnchor []
  let advance := fun (starts : List Date) (d : Date) =>
    if starts.any (fun a => withinCollectionWindow q a d || openJudgment q a d) then d::starts else starts
  return sorted.foldl advance [initial]
def ordinaryDebtExpiry (q : IncomeCollectionStatus) :=
  ((applicableAnchors q).bind List.head?).map (assessmentWindow q)
def courtKeepsDebt (q : IncomeCollectionStatus) :=
  (applicableAnchors q).any (fun xs => xs.any (fun a => openJudgment q a q.today))
def collectionLimitLapsed (q : IncomeCollectionStatus) :=
  q.today.stamp ≥ 20060701 && (ordinaryDebtExpiry q).any (fun d => !periodStillOpen q.today d) &&
    !courtKeepsDebt q
def personalStayToday (q : IncomeCollectionStatus) :=
  q.stays.any (fun s => !s.againstJointDebtor && collectingStayed q.today s.cause)
theorem separate_penalty_not_a_year_reset (x y : CollectibleAssessment) :
    commonCollectionYear x {y with penalty19777_5 := true} = false := by
  simp [commonCollectionYear]
end TaxLaw.StateProcedureLaw
