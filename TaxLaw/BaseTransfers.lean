import TaxLaw.InheritedHome

namespace TaxLaw.Replacement
open California SourceReading

def prop19Move (m : Realty.Move) : Bool := max m.sold.stamp m.acquired.stamp ≥ 20210401

-- Eligible individual (including present trust beneficiary), not a
-- legal entity. One reasonable site and one claimant's residential
-- unit. Values supplied at the respective valuation dates with
-- interperiod inflation and any permitted predamage substitutions.
structure Dwelling where
  move : Realty.Move
  individualAndDocumentedUnit : Bool
  mixedPurchaseAndConstructionDatesAllQualify : Bool
  onlyAdditionalUnitsAreADUs : Bool
  separatelyAlienableADU : Bool
  occupyingOne : Bool
  inspection : Inspector

def combineADUs (x : Dwelling) :=
  x.onlyAdditionalUnitsAreADUs && !x.separatelyAlienableADU && x.occupyingOne

structure Added where
  timelyTransferGranted : Bool
  completed : Date
  notifiedInWriting : Date
  marketIncrement : Nat

-- The subsequent-construction test refers to the original full
-- cash amount. It is distinct from the 105/110% acquisition test.
def protectAddition (m : Realty.Move) (a : Added) :=
  a.timelyTransferGranted && m.acquired.stamp ≤ a.completed.stamp &&
    ISO.within m.sold 24 a.completed && ISO.within a.completed 6 a.notifiedInWriting &&
    m.replacementFullCash+a.marketIncrement ≤ m.originalAdjustedFullCash

theorem later_construction (m : Realty.Move) (a : Added)
    (h : m.originalAdjustedFullCash < m.replacementFullCash+a.marketIncrement) :
    protectAddition m a = false := by simp [protectAddition,Nat.not_le.mpr h]

def newMove (x : Dwelling × Option Added) :=
  let m := x.1.move
  (Realty.replace m,combineADUs x.1,x.2.any (protectAddition m),
   disclosure x.1.inspection,
   "Quarterly report to BOE. BOE consultation, emergency regulations and forms. Timely excess refund or cancellation under supplemental assessment. Factor late grant for inflation and additions.")

def anywhere : Article "CA:69.6" := ⟨direct
  (fun x => prop19Move x.1.move && x.1.individualAndDocumentedUnit &&
       x.1.mixedPurchaseAndConstructionDatesAllQualify) newMove⟩

structure Legacy where
  x : Dwelling
  spouseLivesTogether : Bool
  spouseAgeAtSale : Nat
  spouseSeverelyPermanentlyDisabled : Bool
  recordOwnerSpouse : Bool
  disabledAfterPriorAgeRelief : Bool
  exemptAtCalamity : Bool
  localCounty : Bool
  dulyAdoptedCountyOptInFrom : Option Date
  eligibleOldReplacementTreatmentOfSale : Bool
  remainingCommunitySpousesSeparate : Bool
  sameUnitCompetesAndSeparate : Bool
  chosenByAgreement : Bool
  subsectionKExtraWindowOrM : Bool
  continuedToOwnReplacement : Bool
  claimedOnExpiredOrdinanceInError : Bool

def percent (m : Realty.Move) := match Realty.timing m with
  | .beforeOrSame => 100 | .firstYear => 105 | .secondYear => 110

def countyOld (x : Legacy) :=
  let t := x.x.move.acquired.stamp
  if x.localCounty then decide (t ≥ 19861106) else
    19881109 ≤ t && x.dulyAdoptedCountyOptInFrom.any (fun d => d.stamp ≤ t)

def eligibleOld (x : Legacy) :=
  let m := x.x.move
  let spouse := x.spouseLivesTogether && !x.remainingCommunitySpousesSeparate
  let disabled := (m.severelyPermanentlyDisabled || (spouse && x.spouseSeverelyPermanentlyDisabled)) &&
                  m.acquired.stamp ≥ 19900606
  let age := m.ageAtSale ≥ 55 || (spouse && x.spouseAgeAtSale ≥ 55)
  let unusedOrLater := m.priorAgeOrDisabilityTransfers == 0 ||
    (m.priorAgeOrDisabilityTransfers == 1 && disabled && x.disabledAfterPriorAgeRelief)
  !prop19Move m && (age || disabled) && unusedOrLater && countyOld x &&
    x.x.individualAndDocumentedUnit && x.x.mixedPurchaseAndConstructionDatesAllQualify &&
    m.saleForConsideration && (m.saleReassessableAtFullCash || x.eligibleOldReplacementTreatmentOfSale) &&
    m.bothInCalifornia && Realty.inWindow m.sold m.acquired &&
    (m.originalOwnedOccupiedExemptOn == m.sold || x.exemptAtCalamity ||
     Realty.inWindow m.originalOwnedOccupiedExemptOn m.acquired) &&
    m.occupiesEligibleReplacementAtFiling && x.continuedToOwnReplacement &&
    (!x.sameUnitCompetesAndSeparate || x.chosenByAgreement) &&
    100*m.replacementFullCash ≤ percent m*m.originalAdjustedFullCash

def oldRelief (x : Legacy) : Realty.Award :=
  let m := x.x.move
  if !eligibleOld x then .unavailable
  else if !x.subsectionKExtraWindowOrM && ISO.within m.acquired 36 m.filed then .retroactive
  else .prospective m.filed.year

theorem disjoint_era (x : Legacy) (h : prop19Move x.x.move = true) :
    oldRelief x = .unavailable := by simp [oldRelief,eligibleOld,h]

structure Rescind where
  signedOriginalFiledWithSameAssessor : Bool
  feePaidReasonable : Bool
  beforeCheckFirstPaymentOrDelinquency : Bool
  daysUntilVacated : Option Nat
  granted : Date
  delivered : Date
  increasedBaseOrWrongExemption : Bool

def specialRescind (x : Rescind) :=
  x.daysUntilVacated.any (· ≤ 90) && ISO.within x.granted 72 x.delivered

def rescind (x : Rescind) :=
  x.signedOriginalFiledWithSameAssessor && x.feePaidReasonable &&
    (x.beforeCheckFirstPaymentOrDelinquency || specialRescind x)

def escapeFrom (x : Rescind) :=
  if rescind x && specialRescind x && x.increasedBaseOrWrongExemption then
    some (⟨x.delivered.year,7,1⟩ : Date) else none

def oldMove (p : Legacy × Option Added × Option Rescind) :=
  let x := p.1
  let m := x.x.move
  let relief := oldRelief x
  let taken := relief != .unavailable && !p.2.2.any rescind
  (relief,max m.sold.stamp m.acquired.stamp,if taken then some m.originalAdjustedBase else none,
   taken && x.recordOwnerSpouse, taken && p.2.1.any (protectAddition m),
   x.claimedOnExpiredOrdinanceInError,p.2.2.bind escapeFrom,disclosure x.x.inspection,
   "Report quarterly. Timely excess refund. Late base factored for inflation and construction. No past refunds under (k) or (m). Special rescission may cause supplemental or escape plus §506 interest.")

def opting : Article "CA:69.5" := ⟨direct (fun p => !prop19Move p.1.x.move) oldMove⟩

theorem six_year_rescission (x : Rescind) (signed : x.signedOriginalFiledWithSameAssessor = true)
    (paid : x.feePaidReasonable = true) (vacated : specialRescind x = true) :
    rescind x = true := by simp [rescind,signed,paid,vacated]

end TaxLaw.Replacement
