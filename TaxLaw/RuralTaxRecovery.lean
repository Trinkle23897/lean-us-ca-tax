import TaxLaw.SpecialUseLand

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw Succession
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
open California (Date)

structure MaterialUse where
  spouse : Bool
  linealDescendant : Bool
  youngerThan21 : Bool
  unableToParticipate : Bool
  student152InTheseYears : Bool
  netCashRentOnlyToTheirFamily : Bool
  /-- Disjoint months in the worst applicable eight-year period.
      Exclude conversion gaps. The last two entries are subsets of
      the heir months where only active management was performed. -/
  noMaterialWhileDecedent : Nat
  noMaterialWhileHeirs : Nat
  heirMadeBusinessDecisions : Nat
  fiduciaryMadeBusinessDecisions : Nat
  deriving Repr, ToJson, FromJson
def eligibleManager (m : MaterialUse) :=
  m.spouse || m.youngerThan21 || m.unableToParticipate || m.student152InTheseYears
def canUseFiduciary (m : MaterialUse) := m.youngerThan21 || m.unableToParticipate
def countedManagement (m : MaterialUse) :=
  (if eligibleManager m then m.heirMadeBusinessDecisions else 0) +
    if canUseFiduciary m then m.fiduciaryMadeBusinessDecisions else 0
def failedParticipation (m : MaterialUse) : Bool :=
  m.noMaterialWhileDecedent + m.noMaterialWhileHeirs - countedManagement m > 36
def leaseProtected (m : MaterialUse) := m.netCashRentOnlyToTheirFamily && (m.spouse || m.linealDescendant)

structure FarmEvent where
  day : Date
  heirDeath : Option Date
  firstUseAfterDeath : Date
  daysExcludedForConversionInParticipationWindow : Nat
  priorAwardOnSamePortion : Bool
  disposed : Bool
  withinHeirFamily : Bool
  qualifiedConservationContribution : Bool
  ceasedUse : Bool
  material : MaterialUse
  reducedValueOfHeirsInterest : Nat
  attributableReduction : Nat
  portionDisposedOrCeased : Nat × Nat
  atArmsLength : Bool
  realized : Nat
  market : Nat
  previousTaxOnOtherPortionsCents : Nat
  severanceOrTimberRight : Bool
  wholeWoodlandMarket : Nat
  pastTimberTaxCents : Nat
  replacement : ReplacementKind
  qualifiesAndSameUse : Bool
  replacementCostOrExchangeFMV : Nat
  otherPropertyIn1031 : Bool
  notifiedSecretary : Option Date
  replacementDecisionNotified : Option Date
  requestedMaximum : Option Date
  sufficientBond : Bool
  deriving Repr, ToJson, FromJson

def grantedGrace (d : Date) (e : FarmEvent) :=
  d.stamp ≤ e.firstUseAfterDeath.stamp && e.firstUseAfterDeath.stamp < (later d 24).stamp
def initialGapDays (d : Date) (e : FarmEvent) :=
  if grantedGrace d e then civilDay e.firstUseAfterDeath - civilDay d - 1 else 0
def periodIncludes (d : Date) (e : FarmEvent) :=
  d.stamp < e.day.stamp && e.heirDeath.all (fun b => e.day.stamp < b.stamp) &&
    civilDay e.day ≤ civilDay (later d 120) + initialGapDays d e
def endedUse (d : Date) (e : FarmEvent) :=
  failedParticipation e.material ||
    (e.ceasedUse && !leaseProtected e.material && !(grantedGrace d e && e.day.stamp < e.firstUseAfterDeath.stamp))
def externalSale (e : FarmEvent) :=
  e.disposed && !e.withinHeirFamily && !e.qualifiedConservationContribution
def conversion1033 (e : FarmEvent) :=
  e.replacement == .converted1033a1 || e.replacement == .timelyPurchase1033a2
def valueReceived (e : FarmEvent) :=
  if e.atArmsLength && (e.disposed || e.severanceOrTimberRight) then e.realized else e.market
def specialPortionCents (e : FarmEvent) :=
  DRD.ratio e.portionDisposedOrCeased.1 e.portionDisposedOrCeased.2 (e.reducedValueOfHeirsInterest*100)
def allocatedBenefit (e : FarmEvent) (drop savingsCents : Nat) :=
  DRD.ratio e.attributableReduction drop savingsCents
def timberCeiling (e : FarmEvent) (available : Nat) :=
  min available (100*(e.wholeWoodlandMarket-e.reducedValueOfHeirsInterest)) - e.pastTimberTaxCents
def beforeReplacement (e : FarmEvent) (benefit : Nat) :=
  let available := benefit-e.previousTaxOnOtherPortionsCents
  if e.severanceOrTimberRight then min (100*valueReceived e) (timberCeiling e available)
  else min (available-e.pastTimberTaxCents) (100*valueReceived e-specialPortionCents e)
def reliefAmount (e : FarmEvent) (ifFullyTaxed : Nat) :=
  if !e.qualifiesAndSameUse then 0 else
    match e.replacement with
    | .none => 0
    | .likeKind1031 =>
      if !e.otherPropertyIn1031 then ifFullyTaxed else
        min ifFullyTaxed (DRD.ratio e.replacementCostOrExchangeFMV e.market ifFullyTaxed)
    | _ => if e.replacementCostOrExchangeFMV ≥ e.realized then ifFullyTaxed else
        DRD.ratio e.replacementCostOrExchangeFMV e.realized ifFullyTaxed

def recaptureEvent (x : RuralEstate) (e : FarmEvent) :=
  periodIncludes x.death e && !e.priorAwardOnSamePortion &&
    (externalSale e || endedUse x.death e || (woodlandElection x && e.severanceOrTimberRight))
def estateRecovered (x : RuralEstate) (e : FarmEvent) (benefit : Nat) :=
  let amount := beforeReplacement e benefit
  if recaptureEvent x e then amount - reliefAmount e amount else 0
def assessmentFloor (e : FarmEvent) : Option Date := do
  let due ← e.notifiedSecretary
  let other ← if e.replacement == .none then some due else e.replacementDecisionNotified
  guard (due.valid && e.day.stamp ≤ due.stamp && other.valid && e.day.stamp ≤ other.stamp)
  return later (if due.stamp < other.stamp then other else due) 36

theorem additional_cap (x : RuralEstate) (e : FarmEvent) (benefit : Nat) :
    estateRecovered x e benefit ≤ benefit ∧
    (e.priorAwardOnSamePortion = true → estateRecovered x e benefit = 0) := by
  simp only [estateRecovered,beforeReplacement,timberCeiling,recaptureEvent]
  grind

structure RuralReturn where
  facts : RuralEstate
  ordinaryTaxBase : TransferBase
  specialDeductions : List Nat
  otherCreditsBeforeCents : Nat
  otherCreditsAfterCents : Nat
  event : FarmEvent
  interestAllocationAndPeriodsVerified : Bool
  deriving Repr, ToJson, FromJson
structure LandTax where
  valuationDecrease : Nat
  federalBeforeCents : Nat
  federalAfterCents : Nat
  stateEstateCents : Nat
  eligibleReductionForInterest : Nat
  taxBenefitForInterestCents : Nat
  additionalCents : Nat
  personallyDueCents : Nat
  dueDate : Option Date
  assessmentPeriodEndsNoEarlierThan : Option Date
  deriving DecidableEq, ToJson, Repr

def ruralReturn (s : RuralReturn) : Option LandTax := do
  let x := s.facts
  let d := x.death
  let e := s.event
  let t := s.ordinaryTaxBase
  let reduction ← ruralReduction x
  guard (s.interestAllocationAndPeriodsVerified && t.death == d && x.domesticDecedent == t.citizenOrDomiciled &&
    t.grossForTax == x.grossBeforeElection && t.allowableDeductions.sum ≥ x.liens &&
    s.specialDeductions.sum ≥ x.liens && (reduction > 0 || (s.specialDeductions == t.allowableDeductions &&
      s.otherCreditsBeforeCents == s.otherCreditsAfterCents)) &&
    e.day.valid && e.heirDeath.all Date.valid && e.firstUseAfterDeath.valid &&
    e.material.noMaterialWhileDecedent+e.material.noMaterialWhileHeirs ≤ 96 &&
    e.material.heirMadeBusinessDecisions+e.material.fiduciaryMadeBusinessDecisions ≤ e.material.noMaterialWhileHeirs &&
    e.portionDisposedOrCeased.1 > 0 && e.portionDisposedOrCeased.1 ≤ e.portionDisposedOrCeased.2 &&
    e.attributableReduction ≤ reduction && e.reducedValueOfHeirsInterest ≤ x.allDesignatedFMV-reduction &&
    (!e.severanceOrTimberRight || woodlandElection x) &&
    (e.replacement == .none || (e.disposed && !endedUse x.death e)) &&
    (e.replacement != .likeKind1031 || e.market > 0))
  let ordinary ← transferBill t
  let special ← transferBill {t with grossForTax := t.grossForTax-reduction,allowableDeductions := s.specialDeductions}
  let gross := ordinary.afterUnifiedCents-s.otherCreditsBeforeCents
  let net := special.afterUnifiedCents-s.otherCreditsAfterCents
  let attributable := allocatedBenefit e reduction (gross-net)
  let bill := estateRecovered x e attributable
  return ⟨reduction,gross,net,special.caDeathCents,e.attributableReduction,attributable,bill,
    if e.sufficientBond then 0 else bill,if bill > 0 then some (later e.day 6) else none,assessmentFloor e⟩

def farmElectionRule (k : String) (s : RuralReturn) : Option (Resolution LandTax) := do
  guard (k == "US:2032A")
  let r ← ruralReturn s
  return .onlyWhen true r r
theorem farmElection_cases (k : String) (s : RuralReturn) (r : LandTax) :
    resolve (farmElectionRule k) s = some r ↔ permits (farmElectionRule k) s r :=
  prescribed_effect _ _ _
end TaxLaw.IncomeDeductionsLaw
