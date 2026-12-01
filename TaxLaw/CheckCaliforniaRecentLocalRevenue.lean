import TaxLaw.CheckCaliforniaCalendarPowers

namespace TaxLaw.CheckCalifornia.Recent
open Lean StatutoryCheck

open California (Date)

inductive Transit where
  | district | authority | city | county | other
  deriving DecidableEq, Repr, ToJson, FromJson

structure Bus where
  owner : Transit
  dayFuelUsed : Date
  ownsAndOperatesLocalSystemDirectlyOrThroughWhollyOwnedNonprofit : Bool
  charter5360 : Bool
  service5353aOrE : Bool
  contractNotCommonCarriage : Bool
  useFuelGallons : Nat
  deriving Repr, ToJson, FromJson


def transitRun (x : Bus) : Outcome Nat :=
  ordinaryWhen (x.dayFuelUsed.valid && (x.dayFuelUsed.year == 2025 || x.dayFuelUsed.year == 2026) &&
    x.ownsAndOperatesLocalSystemDirectlyOrThroughWhollyOwnedNonprofit &&
    !x.charter5360 && !(x.service5353aOrE && x.contractNotCommonCarriage) &&
    x.owner != .other && (x.owner != .county || x.dayFuelUsed.year == 2026))
    (x.useFuelGallons)

def transitLaw (x : Bus) : Outcome Nat → Prop :=
  effectLaw ((x.owner ∈ [Transit.district,.authority,.city] ∨ (x.dayFuelUsed.year = 2026 ∧ x.owner = .county)) ∧
    ¬x.charter5360 ∧ (x.service5353aOrE → ¬x.contractNotCommonCarriage) ∧
    x.ownsAndOperatesLocalSystemDirectlyOrThroughWhollyOwnedNonprofit ∧
    2025 ≤ x.dayFuelUsed.year ∧ x.dayFuelUsed.year < 2027 ∧ x.dayFuelUsed.valid)
    fun v => v = x.useFuelGallons*1

theorem transit_agrees (x : Bus) (y : Outcome Nat) :
    transitRun x = y ↔ transitLaw x y := by
  apply effect_agrees
  · cases x.owner <;> simp <;> grind
  · intro v; simp; omega

def transit : Rule := rule transitLaw transitRun transit_agrees ⟨.county,⟨2025,12,31⟩,true,false,false,false,1100⟩


theorem county_begins_next_quarter :
    transitRun ⟨.county,⟨2025,10,1⟩,true,false,false,false,2⟩ = .outside ∧
    transitRun ⟨.county,⟨2026,1,1⟩,true,false,false,false,2⟩ = .ordinary 2 :=
  by decide +kernel

structure Collected where
  determinationArticle : Nat
  decisionYear : Nat
  knowingCollectionSalesReimbursementOrUseTax : Bool
  monthsOfLiability : Nat
  unremittedOnTimeCents : Nat
  taxOnWhichCollectedCents : Nat
  reasonableCauseOrCircumstancesBeyondControl : Bool
  ordinaryCare : Bool
  willfulNeglect : Bool
  deriving Repr, ToJson, FromJson


def collectedRun (x : Collected) : Outcome Nat :=
  ordinaryWhen (x.decisionYear == 2025 && [2,3,4].contains x.determinationArticle &&
    x.knowingCollectionSalesReimbursementOrUseTax && x.monthsOfLiability > 0 &&
    x.unremittedOnTimeCents > 150000*x.monthsOfLiability &&
    4*x.unremittedOnTimeCents > x.taxOnWhichCollectedCents &&
    !(x.reasonableCauseOrCircumstancesBeyondControl && x.ordinaryCare && !x.willfulNeglect))
    (40*x.unremittedOnTimeCents)

def collectedLaw (x : Collected) : Outcome Nat → Prop :=
  effectLaw (x.knowingCollectionSalesReimbursementOrUseTax ∧ x.decisionYear = 2025 ∧
    2 ≤ x.determinationArticle ∧ x.determinationArticle < 5 ∧ x.monthsOfLiability ≠ 0 ∧
    x.unremittedOnTimeCents*100 > max (15000000*x.monthsOfLiability) (25*x.taxOnWhichCollectedCents) ∧
    (x.ordinaryCare → x.reasonableCauseOrCircumstancesBeyondControl → x.willfulNeglect))
    fun v => v = x.unremittedOnTimeCents*40

theorem collected_agrees (x : Collected) (y : Outcome Nat) :
    collectedRun x = y ↔ collectedLaw x y := by
  apply effect_agrees
  · simp; grind
  · intro v; omega

def collected : Rule := rule collectedLaw collectedRun collected_agrees ⟨2,2025,true,3,500000,1600000,false,true,false⟩


structure LocalReport where
  missedRequiredPublicationOrSubmission : Bool
  daysUncuredAfterApplicableNoticePeriod : Nat
  deriving Repr, ToJson, FromJson


def failureRun (x : LocalReport) : Outcome Nat :=
  ordinaryWhen (x.missedRequiredPublicationOrSubmission)
    (1000*min x.daysUncuredAfterApplicableNoticePeriod 180 +
     4000*min (x.daysUncuredAfterApplicableNoticePeriod-180) 185)

def failureLaw (x : LocalReport) : Outcome Nat → Prop :=
  effectLaw (x.missedRequiredPublicationOrSubmission)
    fun v => let d := x.daysUncuredAfterApplicableNoticePeriod
      (d ≤ 180 ∧ v = 1000*d) ∨ (180 < d ∧ d < 365 ∧ v = 180000+4000*(d-180)) ∨
        (d ≥ 365 ∧ v = 920000)

theorem failure_agrees (x : LocalReport) (y : Outcome Nat) :
    failureRun x = y ↔ failureLaw x y := by
  apply effect_agrees
  · rfl
  · intro v; dsimp; omega

def failure : Rule := rule failureLaw failureRun failure_agrees ⟨true,181⟩


structure Sonoma where
  election : Date
  countyOrCityWithinCounty : Bool
  transportationAuthority : Bool
  specialRatherThanGeneral : Bool
  combinedBasisPointsForIssuer : Nat
  wouldExceedStatewideCap : Bool
  ordinanceAdoptedWithRequiredVotes : Bool
  approvedByVotersUnderArticleXIIIC : Bool
  otherwiseConformsToPart1_6 : Bool
  deriving Repr, ToJson, FromJson


def sonomaRun (x : Sonoma) : Outcome Bool :=
  ordinaryWhen (x.wouldExceedStatewideCap && x.election.valid)
    ((x.countyOrCityWithinCounty || (x.transportationAuthority && x.specialRatherThanGeneral)) &&
      x.combinedBasisPointsForIssuer ≤ 100 && x.election.stamp ≥ 20181106 && x.election.stamp < 20260101 &&
      x.ordinanceAdoptedWithRequiredVotes && x.approvedByVotersUnderArticleXIIIC && x.otherwiseConformsToPart1_6)

def sonomaLaw (x : Sonoma) : Outcome Bool → Prop :=
  effectLaw (x.election.valid ∧ x.wouldExceedStatewideCap)
    fun v => v ↔ x.otherwiseConformsToPart1_6 ∧ x.approvedByVotersUnderArticleXIIIC ∧
      x.ordinanceAdoptedWithRequiredVotes ∧ 20181106 ≤ x.election.stamp ∧ x.election.stamp < 20260101 ∧
      x.combinedBasisPointsForIssuer < 101 ∧
      ((x.specialRatherThanGeneral ∧ x.transportationAuthority) ∨ x.countyOrCityWithinCounty)

theorem sonoma_agrees (x : Sonoma) (y : Outcome Bool) :
    sonomaRun x = y ↔ sonomaLaw x y := by
  apply effect_agrees
  · simp; grind
  · intro v; rw [bool_equivalence]; simp; grind

def sonoma : Rule := rule sonomaLaw sonomaRun sonoma_agrees ⟨⟨2025,11,4⟩,false,true,true,100,true,true,true,true⟩

end TaxLaw.CheckCalifornia.Recent
