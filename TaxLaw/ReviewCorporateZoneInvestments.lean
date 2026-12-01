import TaxLaw.ReviewEvidence
import TaxLaw.QualifiedZoneAssets

namespace TaxLaw.ReviewCorporate
open CodeConstructionLaw ReviewEvidence
open Lean (FromJson ToJson)

open California (Date)
open BusinessCreditsLaw (ZoneProperty InvestmentKind QualifyingBusiness operatingInZone validQozPeriod
  localBusinessProperty)

/-- Notice 2026-40 §5.01. Amounts counted as spent under binding
    contracts exclude amounts already in the actual expenditure figure. -/
structure TransitionPlan where
  adopted : Date
  scheduledWorkingCapital : Nat
  receivedThrough2026 : Nat
  spentThrough2026 : Nat
  remainingBoundBefore2027 : Nat
  writtenZoneDevelopmentDesignationAndValidSpendingSchedule : Bool
  acquisitionAndUseSubstantiallyConsistent : Bool
  deriving Repr, ToJson, FromJson

def qualifiesTransition (p : TransitionPlan) :=
  p.adopted.valid && p.adopted.year ≤ 2026 && p.scheduledWorkingCapital > 0 &&
    10*p.receivedThrough2026 ≥ p.scheduledWorkingCapital &&
    20*(p.spentThrough2026 + p.remainingBoundBefore2027) ≥ p.scheduledWorkingCapital &&
    p.writtenZoneDevelopmentDesignationAndValidSpendingSchedule &&
    p.acquisitionAndUseSubstantiallyConsistent

def ownershipInterest (k : InvestmentKind) :=
  k == .domesticStock || k == .domesticPartnership

/-- For an equity interest, the tract represents the earliest applicable
    designation for the issuer's properties. Amounts use an accepted method;
    holding-period percentages include applicable regulatory adjustments. -/
structure ZoneLot where
  value : Nat
  property : ZoneProperty
  transitionPlan : Option TransitionPlan := none
  ordinaryReplacementWithoutExpansion : Bool := false
  issuerActiveByLegacyTractExpiration : Bool := false
  /-- Measure holding-period use for direct property. For an issuer,
      measure qualifying tangible property with substantially all rural use. -/
  entirelyRuralTracts : Bool := false
  ruralTestBP : Nat := 0
  deriving Repr, ToJson, FromJson

def heldAfterApplicableDate (l : ZoneLot) (start : Date) : Bool :=
  let p := l.property
  if p.acquired.year ≤ 2026 then p.acquired.stamp > 20171231
  else if p.tract.certified.stamp > 20250704 then p.acquired.stamp > start.stamp
  else l.transitionPlan.any qualifiesTransition ||
    (!ownershipInterest p.kind && l.ordinaryReplacementWithoutExpansion)

def zoneInEffectFor (l : ZoneLot) (start stop : Date) :=
  let p := l.property
  let continuation :=
    if ownershipInterest p.kind then
      l.issuerActiveByLegacyTractExpiration || l.transitionPlan.any qualifiesTransition
    else p.acquired.stamp ≤ stop.stamp || l.transitionPlan.any qualifiesTransition ||
      l.ordinaryReplacementWithoutExpansion
  start.stamp ≤ p.measure.stamp &&
    (p.measure.stamp ≤ stop.stamp ||
      (p.tract.certified.stamp ≤ 20250704 && p.measure.year ≤ 2047 && continuation))

/-- Evaluate at a fund measurement date. The five-year tangible-property
    grace period applies to business-level property under (d)(3)(B), so
    direct fund holdings use the actual local-property test. -/
def qualifiedLot (l : ZoneLot) : Option Bool := do
  let p := l.property
  if p.kind == .anotherFund then return false
  guard (p.measure.valid && p.acquired.valid && p.disposed.all Date.valid &&
    p.allocationsAndRegulatoryExceptionsVerified && p.operatingTimeBP ≤ 10000 &&
    p.shareOfTimeAtLeast70PercentUseBP ≤ 10000)
  if p.acquired.stamp > p.measure.stamp || p.disposed.any (·.stamp ≤ p.measure.stamp) then return false
  let (start,stop) ← validQozPeriod p.tract
  if !heldAfterApplicableDate l start || !zoneInEffectFor l start stop then return false
  if ownershipInterest p.kind then
    if !p.originalIssueSolelyForCash || p.operatingTimeBP < 9000 ||
       (p.kind == .domesticStock && p.redemptionsBarred) then return false
    if p.organizedForBusiness then return true
    let issuer ← p.operatingAtIssue
    return operatingInZone issuer
  let property := {p with notice2025Rural := p.notice2025Rural || l.entirelyRuralTracts}
  return localBusinessProperty property

/-- This applies the existing 70% substantial-use and tangible-property
    standards and the 90% holding-period standard to the new rural test.
    Official tract classification and measured rural percentages are inputs. -/
def countsAsRural (l : ZoneLot) :=
  l.entirelyRuralTracts && l.ruralTestBP ≥ (if ownershipInterest l.property.kind then 7000 else 9000)

structure ZoneValuation where
  asOf : Date
  /-- Excludes assets omitted from both numerator and denominator under
      a regulatory election. Gross assets for §6726 are supplied separately. -/
  testedTotal : Nat
  candidateLots : List ZoneLot
  deriving Repr, ToJson, FromJson

structure ZoneBalance where
  total : Nat
  qualified : Nat
  rural : Nat
  deriving Repr, DecidableEq

def zoneBalance (date : Date) (snapshot : ZoneValuation) : Option ZoneBalance := do
  guard (date.valid && snapshot.asOf == date && snapshot.testedTotal > 0 &&
    (snapshot.candidateLots.map (·.value)).sum ≤ snapshot.testedTotal)
  let mut qualifying := 0
  let mut rural := 0
  for l in snapshot.candidateLots do
    guard (l.property.measure == date && l.ruralTestBP ≤ 10000)
    if (← qualifiedLot l) then
      qualifying := qualifying+l.value
      if countsAsRural l then rural := rural+l.value
  return ⟨snapshot.testedTotal,qualifying,rural⟩

def exampleBusiness : QualifyingBusiness := ⟨7000,5000,false,4000,499,false⟩
def originalStock (d : Date) : ZoneLot :=
  let p : ZoneProperty :=
    {tract := BusinessCreditsLaw.previousZone,kind := .domesticStock,acquired := ⟨2026,3,1⟩,measure := d
     periodStart := ⟨2026,3,1⟩,originalIssueSolelyForCash := true,operatingAtIssue := some exampleBusiness
     operatingTimeBP := 10000,allocationsAndRegulatoryExceptionsVerified := true}
  {value := 9500000,property := p,issuerActiveByLegacyTractExpiration := true}

theorem funded_transition_requires_both_thresholds (p : TransitionPlan)
    (h : qualifiesTransition p) :
    p.scheduledWorkingCapital ≤ 10*p.receivedThrough2026 ∧
    p.scheduledWorkingCapital ≤ 20*(p.spentThrough2026+p.remainingBoundBefore2027) := by
  simp only [qualifiesTransition, Bool.and_eq_true, decide_eq_true_eq] at h
  grind

theorem legacy_stock_and_2027_transition :
    let x := originalStock ⟨2027,6,30⟩
    let now := {x with property := {x.property with acquired := ⟨2027,3,1⟩}}
    let plan : TransitionPlan := ⟨⟨2026,12,31⟩,1000,100,20,30,true,true⟩
    qualifiedLot x = some true ∧ qualifiedLot now = some false ∧
    qualifiedLot {now with transitionPlan := some plan} = some true ∧
    qualifiedLot {now with transitionPlan := some {plan with receivedThrough2026 := 99}} = some false ∧
    qualifiedLot {now with transitionPlan := some {plan with remainingBoundBefore2027 := 29}} = some false ∧
    qualifiedLot {x with property := {x.property with redemptionsBarred := true}} = some false ∧
    operatingInZone exampleBusiness = true ∧
    operatingInZone {exampleBusiness with nonqualifyingFinancialBP := 500} = false := by decide +kernel

end TaxLaw.ReviewCorporate
