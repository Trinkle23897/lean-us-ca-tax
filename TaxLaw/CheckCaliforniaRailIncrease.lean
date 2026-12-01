import TaxLaw.CheckCaliforniaDeficiencyService

namespace TaxLaw.CheckCalifornia
open Lean California StatutoryCheck

structure CarCorrection where
  account : Account
  priorAssessmentTaxCents : Nat
  correctedTaxCents : Nat
  levy : Date
  correctionStatementMailed : Date
  deriving Repr, ToJson, FromJson

def decemberAfter (d : Date) : Date :=
  let thisYear := Date.mk d.year 12 10
  if d.stamp < thisYear.stamp then thisYear else ⟨d.year+1,12,10⟩

def decemberFollowing (levy day : Date) : Prop :=
  let boundary := (Date.mk levy.year 12 10).stamp
  day.month = 12 ∧ day.day = 10 ∧
    ((levy.stamp < boundary ∧ day.year = levy.year) ∨
     (levy.stamp ≥ boundary ∧ day.year = levy.year+1))

theorem decemberAfter_agrees (levy d : Date) : decemberAfter levy = d ↔ decemberFollowing levy d := by
  cases d
  simp [decemberAfter,decemberFollowing]
  split <;> grind

structure CarIncrease where
  additionalCentsPayableToBoard : Nat
  payOnOrBefore : Date
  deriving Repr, DecidableEq, ToJson

def carStatement := "Check the levy and mailing dates of the corrected private railroad car assessment."

def carRun (x : CarCorrection) : Outcome CarIncrease :=
  let increase := x.correctedTaxCents - x.priorAssessmentTaxCents
  recordWhen (x.account == .privateRail && increase > 0)
    (x.levy.valid && x.correctionStatementMailed.valid) carStatement
    ⟨increase,Procedure.later (decemberAfter x.levy) (some (Statute.plusDays 15 x.correctionStatementMailed))⟩

def carLaw (x : CarCorrection) : Outcome CarIncrease → Prop :=
  recordLaw (x.correctedTaxCents > x.priorAssessmentTaxCents ∧ x.account = .privateRail)
    (x.correctionStatementMailed.valid ∧ x.levy.valid) carStatement fun r =>
    r.additionalCentsPayableToBoard + x.priorAssessmentTaxCents = max x.priorAssessmentTaxCents x.correctedTaxCents ∧
    ∃ d, decemberFollowing x.levy d ∧ laterTerm d (Statute.plusDays 15 x.correctionStatementMailed) r.payOnOrBefore

theorem car_agrees (x : CarCorrection) (y : Outcome CarIncrease) : carRun x = y ↔ carLaw x y := by
  apply record_agrees
  · simp; grind
  · simp [and_comm]
  · rintro ⟨n,d⟩
    simp [←decemberAfter_agrees,←laterTerm_agrees]
    grind

def additionalRailCarTax : Rule :=
  rule carLaw carRun car_agrees ⟨.privateRail,97000,99000,⟨2025,8,20⟩,⟨2025,11,27⟩⟩

theorem december_cutover :
    carRun ⟨.privateRail,97000,99000,⟨2025,8,20⟩,⟨2025,11,27⟩⟩ = .ordinary ⟨2000,⟨2025,12,12⟩⟩ ∧
    carRun ⟨.privateRail,97000,99000,⟨2025,8,20⟩,⟨2025,11,24⟩⟩ = .ordinary ⟨2000,⟨2025,12,10⟩⟩ ∧
    decemberAfter ⟨2025,12,10⟩ = ⟨2026,12,10⟩ := by decide +kernel

end TaxLaw.CheckCalifornia
