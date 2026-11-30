import TaxLaw.AccuracyOverrides
import TaxLaw.RelatedAssessmentLimits
import TaxLaw.FranchiseOpinionRights
import TaxLaw.AdjustedFranchiseRates
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure CorporateRevision where
  filed : Date
  taxShownDollars : Nat
  reflectsProperElection338 : Bool
  additionalTaxDollars338 : Nat
  deriving Repr, ToJson, FromJson
structure TaxShownByMember where
  part11 : Bool
  required25101 : Bool
  authorized25101_15 : Bool
  liabilityDollars : Nat
  originalFiled : Date
  originalTaxDollars : Nat
  originalDue : Date
  dueIncludingExtensions : Date
  -- Filing order resolves submissions made on the same day.
  revisions : List CorporateRevision
  taxPaidByMay2009Dollars : Nat
  deriving Repr, ToJson, FromJson
def combinedMember (m : TaxShownByMember) := m.part11 && (m.required25101 || m.authorized25101_15)
def memberValid (m : TaxShownByMember) (day : Date) :=
  [m.originalDue,m.dueIncludingExtensions,m.originalFiled].all Date.valid &&
    m.originalDue.stamp ≤ m.dueIncludingExtensions.stamp && m.originalFiled.stamp ≤ day.stamp &&
    m.revisions.all (fun r => r.filed.valid && m.originalFiled.stamp ≤ r.filed.stamp &&
      r.additionalTaxDollars338 ≤ r.taxShownDollars)
def amendmentBy (m : TaxShownByMember) (stamp : Nat) : Option CorporateRevision :=
  m.revisions.foldl (fun best r =>
    if r.filed.stamp ≤ stamp && best.all (fun p => p.filed.stamp ≤ r.filed.stamp)
    then some r else best) none
def firstElection338 (m : TaxShownByMember) (day : Date) : Option CorporateRevision :=
  m.revisions.foldl (fun best r =>
    if r.reflectsProperElection338 && r.filed.stamp ≤ day.stamp &&
      best.all (fun p => r.filed.stamp < p.filed.stamp) then some r else best) none
def pre2008Shown (m : TaxShownByMember) (year day : Date) :=
  if year.year ≥ 2008 then 0
  else min m.taxPaidByMay2009Dollars
    (((amendmentBy m (min day.stamp 20090531)).map (·.taxShownDollars)).getD 0)
def increaseFor338 (m : TaxShownByMember) (year day : Date) :=
  if year.year < 2015 then 0 else
    let first := firstElection338 m day
    -- A timely election is already in the timely reported liability.
    ((first.filter (fun r => r.filed.stamp > m.dueIncludingExtensions.stamp)).map
      (·.additionalTaxDollars338)).getD 0
def corporateShown (m : TaxShownByMember) (year day : Date) :=
  let timely := amendmentBy m (min m.dueIncludingExtensions.stamp day.stamp)
  let reported := (timely.map (·.taxShownDollars)).getD m.originalTaxDollars
  max (pre2008Shown m year day) (reported + increaseFor338 m year day)

inductive CorporateLawEvent where
  | statute | regulation | counselRuling11340_9b | publishedCaliforniaCase | publishedFederalCase | other
  deriving Repr, DecidableEq, ToJson, FromJson
inductive UnderstatementCause where
  | law (kind : CorporateLawEvent) (enactedIssuedOrFinal : Date) (appliesThisYear : Bool)
  | allocation (ftbImposed25137 standardUnrepresentative : Bool)
  | federalMethod (consent446 : Date) (appliesToPart11 : Bool)
  | writtenAdvice (ruling : AdviceRecord)
  deriving Repr, ToJson, FromJson
structure ExplainedUnderstatement where
  dollars : Nat
  -- Each item is a distinct portion. Count it once even if several
  -- statutory defenses would independently release the same amount.
  causes : List UnderstatementCause
  deriving Repr, ToJson, FromJson
structure CorporationPenalty where
  yearStarts : Date
  underlyingAssessment : DeficiencyIssue
  target : TaxShownByMember
  otherMembers : List TaxShownByMember
  itemsOfTarget : List ExplainedUnderstatement
  assessmentWindowOn2015Change : Option DeficiencyIssue
  amountPaidToSatisfyPenaltyCents : Nat
  refundSoughtCents : Nat
  allegingFTBComputationError : Bool
  deriving Repr, ToJson, FromJson
def underlyingDay (x : CorporationPenalty) := x.underlyingAssessment.facts.asOf
def corporateAssessmentOpen (x : DeficiencyIssue) :=
  (noticePeriod x).map (periodStillOpen x.facts.asOf)
def allocationExceptionDate (x : CorporationPenalty) : Option Bool :=
  if (underlyingDay x).stamp < 20150930 then some false
  else if x.yearStarts.year ≥ 2015 then some true
  else x.assessmentWindowOn2015Change.bind (fun a =>
     if a.facts.asOf.stamp == 20150930 &&
        a.facts.dates.periodEnding == x.underlyingAssessment.facts.dates.periodEnding
     then corporateAssessmentOpen a else none)
def penaltyGroup (x : CorporationPenalty) :=
  x.target :: (if combinedMember x.target then x.otherMembers.filter combinedMember else [])
def memberShown (x : CorporationPenalty) (m : TaxShownByMember) :=
  corporateShown m x.yearStarts (underlyingDay x)
def combinedThresholdBase (x : CorporationPenalty) : Sanctions.Exceptional :=
  let g := penaltyGroup x
  ⟨(g.map (·.liabilityDollars)).sum,(g.map (memberShown x)).sum,0,0,0,0,false⟩
def corporateThresholdHit (x : CorporationPenalty) :=
  let group := combinedThresholdBase x
  if x.yearStarts.year ≥ 2010 then Sanctions.large group else decide (Sanctions.gap group > 1000000)
def individualCorporateGap (x : CorporationPenalty) :=
  x.target.liabilityDollars - memberShown x x.target
def controllingLawDate (x : CorporationPenalty) :=
  earlierDay x.target.originalFiled x.target.dueIncludingExtensions
def chiefAdviceForUnderstatement (r : AdviceRecord) :=
  r.chiefCounselRuling && r.recipientSeeksOwnRelief && appropriateRequest r && properAnswer r &&
    actionAfter r && !priorRetraction r && !changedAdvice r && !r.materialMisstatementOrOmission
def corporateDefense (x : CorporationPenalty) : UnderstatementCause → Option Bool
  | .law kind enacted applies =>
    if !enacted.valid then none else some (applies && kind != .other &&
       (controllingLawDate x).stamp < enacted.stamp && enacted.stamp ≤ (underlyingDay x).stamp)
  | .allocation imposed unfair =>
    if imposed && unfair then allocationExceptionDate x else some false
  | .federalMethod consent same =>
    if !consent.valid then none else some (same && x.yearStarts.year ≥ 2015 &&
       x.target.originalDue.stamp < consent.stamp && consent.stamp ≤ (underlyingDay x).stamp)
  | .writtenAdvice advice => some (chiefAdviceForUnderstatement advice)
def excludedCorporatePortion (x : CorporationPenalty) (i : ExplainedUnderstatement) : Option Nat :=
  let flags := i.causes.map (corporateDefense x)
  if flags.contains (some true) then some i.dollars
  else if flags.contains none then none else some 0
def corporateExcluded (x : CorporationPenalty) :=
  (x.itemsOfTarget.mapM (excludedCorporatePortion x)).map List.sum
def largeCorporateCents (x : CorporationPenalty) : Option Nat := do
  guard x.yearStarts.valid
  if !x.target.part11 || x.yearStarts.year < 2003 then return 0
  let day := underlyingDay x
  let d := x.underlyingAssessment.facts.dates
  guard (day.valid && x.yearStarts.stamp ≤ d.periodEnding.stamp &&
    d.periodEnding.stamp ≤ x.target.originalFiled.stamp &&
    d.actualFiled == some x.target.originalFiled &&
    d.statutoryDueIgnoringExtensions == x.target.originalDue &&
    (penaltyGroup x).all (fun m => memberValid m day))
  let active ← corporateAssessmentOpen x.underlyingAssessment
  if !active || !corporateThresholdHit x then return 0
  let gap := individualCorporateGap x
  guard ((x.itemsOfTarget.map (·.dollars)).sum ≤ gap)
  let excluded ← corporateExcluded x
  return 20 * (gap-excluded)
theorem excluded_item_counted_once (x : CorporationPenalty) (p : ExplainedUnderstatement)
    (ok : (p.causes.map (corporateDefense x)).contains (some true)) :
    excludedCorporatePortion x p = some p.dollars := by
  simp only [excludedCorporatePortion,ok,ite_true]
end TaxLaw.StateProcedureLaw
