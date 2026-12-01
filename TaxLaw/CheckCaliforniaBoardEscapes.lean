import TaxLaw.CheckCaliforniaCalendarPowers

namespace TaxLaw.CheckCalifornia
open Lean California StatutoryCheck

inductive PropertyRoll where
  | articleXIIISection19BoardRoll | countyRoll | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure BoardValue where
  roll : PropertyRoll
  assessmentYear : Nat
  taxableValueAtLienDate : Nat
  enrolledValue : Nat
  deriving Repr, ToJson, FromJson

def boardValueExample : BoardValue := ⟨.articleXIIISection19BoardRoll,2021,30000,20000⟩

inductive ValuationOrder where
  | annualFullValueAtOneMinuteAfterMidnightRollForCountyAndCityAuditors (asOf : Date) (fullValue : Nat)
  | assessUnder864 (lienDate : Date) (escapedValue : Nat)
  deriving Repr, DecidableEq, ToJson

def omittedValue (x : BoardValue) := x.taxableValueAtLienDate - x.enrolledValue

def boardMustAdd (x : BoardValue) := x.roll == .articleXIIISection19BoardRoll && omittedValue x != 0

def boardEscape (x : BoardValue) : Prop :=
  x.roll = .articleXIIISection19BoardRoll ∧ x.enrolledValue < x.taxableValueAtLienDate

theorem boardEscape_agrees (x : BoardValue) : boardMustAdd x = true ↔ boardEscape x := by
  simp [boardEscape,boardMustAdd,omittedValue]
  grind

def valuationRun (escape : Bool) (x : BoardValue) : Outcome ValuationOrder :=
  let day := Date.mk x.assessmentYear 1 1
  if escape then ordinaryWhen (boardMustAdd x) (.assessUnder864 day (omittedValue x))
  else ordinaryWhen (x.roll == .articleXIIISection19BoardRoll)
    (.annualFullValueAtOneMinuteAfterMidnightRollForCountyAndCityAuditors day x.taxableValueAtLienDate)

def valuationLaw (escape : Bool) (x : BoardValue) : Outcome ValuationOrder → Prop :=
  effectLaw (x.roll = .articleXIIISection19BoardRoll ∧
      (escape → x.enrolledValue < x.taxableValueAtLienDate)) fun
    | .assessUnder864 day v => escape ∧ day = ⟨x.assessmentYear,1,1⟩ ∧
        v + min x.enrolledValue x.taxableValueAtLienDate = x.taxableValueAtLienDate
    | .annualFullValueAtOneMinuteAfterMidnightRollForCountyAndCityAuditors day v =>
        ¬escape ∧ day = ⟨x.assessmentYear,1,1⟩ ∧ v = x.taxableValueAtLienDate

theorem valuation_agrees (escape : Bool) (x : BoardValue) (y : Outcome ValuationOrder) :
    valuationRun escape x = y ↔ valuationLaw escape x y := by
  cases escape <;> apply effect_agrees
  · simp
  · intro a
    cases a <;> simp [eq_comm]
  · simp [boardEscape_agrees,boardEscape]
  · intro a
    cases a <;> simp [omittedValue] <;> grind

def assessBoardValue (escape : Bool) : Rule :=
  rule (valuationLaw escape) (valuationRun escape) (valuation_agrees escape) boardValueExample

inductive EvasionConduct where
  | conceal | nondisclosure | removal | transfer | misrepresentation | none
  deriving Repr, DecidableEq, ToJson, FromJson

inductive BoardParticipant where
  | board | officer | employee | other | none
  deriving Repr, DecidableEq, ToJson, FromJson

structure EvasionEvent where
  byAssesseeOrAgent : Bool
  causedThisEscape : Bool
  deliberate : Bool
  purposeOfEvadingTax : Bool
  act : EvasionConduct
  fraudulentAct : Bool
  fraudulentOmission : Bool
  collusionWith : BoardParticipant
  deriving Repr, ToJson, FromJson

def eventPenalty (e : EvasionEvent) : Bool :=
  e.byAssesseeOrAgent && e.causedThisEscape &&
    ((e.deliberate && e.purposeOfEvadingTax && e.act != .none) ||
      e.fraudulentAct || e.fraudulentOmission ||
      [BoardParticipant.board,.officer,.employee].contains e.collusionWith)

def conductIn863 (e : EvasionEvent) : Prop :=
  e.causedThisEscape ∧ e.byAssesseeOrAgent ∧
  (e.fraudulentOmission ∨ e.fraudulentAct ∨
    e.collusionWith = .board ∨ e.collusionWith = .employee ∨ e.collusionWith = .officer ∨
    (e.deliberate ∧ e.purposeOfEvadingTax ∧ e.act ∈
      [EvasionConduct.conceal,.nondisclosure,.removal,.transfer,.misrepresentation]))

theorem eventPenalty_agrees (e : EvasionEvent) : eventPenalty e = true ↔ conductIn863 e := by
  unfold eventPenalty conductIn863
  cases e.act <;> simp <;> grind

structure EscapedValue where
  assessment : BoardValue
  unitary : Bool
  events : List EvasionEvent
  deriving Repr, ToJson, FromJson

inductive EscapeAssessment where
  | addToUnallocatedUnit (hundredthsOfValue : Nat)
  | addToNonunitaryAssessment (hundredthsOfValue : Nat)
  | assessWithin (yearsAfterJuly1 : Nat) (anniversary : Date)
  deriving Repr, DecidableEq, ToJson

def escapePenalty (x : EscapedValue) : EscapeAssessment :=
  let amount := 25 * omittedValue x.assessment
  if x.unitary then .addToUnallocatedUnit amount else .addToNonunitaryAssessment amount

def section863Amount (x : EscapedValue) : EscapeAssessment → Prop
  | .addToUnallocatedUnit n => x.unitary ∧ 4*n = 100*omittedValue x.assessment
  | .addToNonunitaryAssessment n => ¬x.unitary ∧ 4*n = 100*omittedValue x.assessment
  | _ => False

theorem section863_agrees (x : EscapedValue) (a : EscapeAssessment) :
    escapePenalty x = a ↔ section863Amount x a := by
  unfold escapePenalty section863Amount
  cases x.unitary <;> cases a <;> simp <;> omega

def stateEscapeRun (limitation : Bool) (x : EscapedValue) : Outcome EscapeAssessment :=
  let penalty := x.events.any eventPenalty
  let a := x.assessment
  if limitation then
    resolveCases (boardMustAdd a) penalty (.assessWithin 4 ⟨a.assessmentYear+4,7,1⟩)
      (.assessWithin 6 ⟨a.assessmentYear+6,7,1⟩)
  else ordinaryWhen (boardMustAdd a && penalty) (escapePenalty x)

def stateEscapeLaw (limitation : Bool) (x : EscapedValue) : Outcome EscapeAssessment → Prop :=
  let mandate := ∃ e ∈ x.events, conductIn863 e
  let a := x.assessment
  if limitation then
    legalCases (boardEscape a) mandate (.assessWithin 4 ⟨a.assessmentYear+4,7,1⟩)
      (.assessWithin 6 ⟨a.assessmentYear+6,7,1⟩)
  else effectLaw (mandate ∧ boardEscape a) (section863Amount x)

theorem stateEscape_agrees (limitation : Bool) (x : EscapedValue) (y : Outcome EscapeAssessment) :
    stateEscapeRun limitation x = y ↔ stateEscapeLaw limitation x y := by
  cases limitation
  · apply effect_agrees
    · simp [boardEscape_agrees,eventPenalty_agrees,and_comm]
    · exact section863_agrees x
  · apply cases_agree
    · exact boardEscape_agrees _
    · simp [eventPenalty_agrees]

def concealment : EvasionEvent := ⟨true,true,true,true,.conceal,false,false,.none⟩
def sampleEscape : EscapedValue := ⟨boardValueExample,true,[concealment]⟩

def assessEscape (limitation : Bool) : Rule :=
  rule (stateEscapeLaw limitation) (stateEscapeRun limitation) (stateEscape_agrees limitation) sampleEscape

theorem escape_must_be_caused_by_this_act :
    stateEscapeRun true sampleEscape = .special (.assessWithin 6 ⟨2027,7,1⟩) ∧
    stateEscapeRun false sampleEscape = .ordinary (.addToUnallocatedUnit 250000) ∧
    stateEscapeRun true {sampleEscape with events := [{concealment with causedThisEscape := false}]} =
      .ordinary (.assessWithin 4 ⟨2025,7,1⟩) := by decide +kernel


structure BoardStatement where
  assessment : BoardValue
  amountEscapingBecauseOfTheseReportingFailures : Nat
  requested : Bool
  due830 : Date
  filed : Option Date
  prescribedStatementOrReport : Bool
  taxableTangiblePropertyDataInaccurate : Bool
  willful : Bool
  fraudulent : Bool
  reasonableCauseShownToBoard : Bool
  ordinaryCareShownToBoard : Bool
  noWillfulNeglectShownToBoard : Bool
  writtenPenaltyAbatementApplicationFiledWithBoard : Option Date
  reductionApplicationDue : Date
  deriving Repr, ToJson, FromJson

def requiresStatementPenalty (x : BoardStatement) : Bool :=
  boardMustAdd x.assessment && x.amountEscapingBecauseOfTheseReportingFailures != 0 &&
    ((x.requested && !x.filed.any (fun d => decide (d.stamp ≤ x.due830.stamp))) ||
      (x.filed.isSome && x.prescribedStatementOrReport && x.taxableTangiblePropertyDataInaccurate))

def statementFailure (x : BoardStatement) : Prop :=
  boardEscape x.assessment ∧ 0 < x.amountEscapingBecauseOfTheseReportingFailures ∧
    ((x.prescribedStatementOrReport ∧ x.taxableTangiblePropertyDataInaccurate ∧ x.filed ≠ none) ∨
     (x.requested ∧ ∀ d, x.filed = some d → x.due830.stamp < d.stamp))

theorem statementFailure_agrees (x : BoardStatement) :
    requiresStatementPenalty x = true ↔ statementFailure x := by
  unfold requiresStatementPenalty statementFailure
  cases x.filed <;> simp [boardEscape_agrees] <;> grind

structure AdditionalEnrollment where
  assessUnder864 : Nat
  penaltyInHundredths : Nat
  boardMustAbateInWholeOrPart : Bool
  deriving Repr, DecidableEq, ToJson

def statementAmount (x : BoardStatement) : AdditionalEnrollment :=
  let a := min (omittedValue x.assessment) x.amountEscapingBecauseOfTheseReportingFailures
  ⟨a,(if x.willful || x.fraudulent then 25 else 10)*a,
   x.reasonableCauseShownToBoard && x.ordinaryCareShownToBoard && x.noWillfulNeglectShownToBoard &&
     x.writtenPenaltyAbatementApplicationFiledWithBoard.any (fun d => decide (d.stamp ≤ x.reductionApplicationDue.stamp))⟩

def additionalEnrollmentLaw (x : BoardStatement) (r : AdditionalEnrollment) : Prop :=
  let a := min x.amountEscapingBecauseOfTheseReportingFailures (omittedValue x.assessment)
  r.assessUnder864 = a ∧
  ((x.willful ∨ x.fraudulent) → 4*r.penaltyInHundredths = 100*a) ∧
  ((¬x.willful ∧ ¬x.fraudulent) → 10*r.penaltyInHundredths = 100*a) ∧
  (r.boardMustAbateInWholeOrPart ↔ x.noWillfulNeglectShownToBoard ∧ x.ordinaryCareShownToBoard ∧
    x.reasonableCauseShownToBoard ∧ ∃ d, x.writtenPenaltyAbatementApplicationFiledWithBoard = some d ∧
      d.stamp ≤ x.reductionApplicationDue.stamp)

theorem statementAmount_agrees (x : BoardStatement) (r : AdditionalEnrollment) :
    statementAmount x = r ↔ additionalEnrollmentLaw x r := by
  rcases r with ⟨v,n,b⟩
  unfold statementAmount additionalEnrollmentLaw
  dsimp only
  rw [AdditionalEnrollment.mk.injEq,bool_equivalence _ b,Nat.min_comm]
  cases x.writtenPenaltyAbatementApplicationFiledWithBoard <;> simp <;> grind

def boardStatementRun (x : BoardStatement) : Outcome AdditionalEnrollment :=
  recordWhen (requiresStatementPenalty x)
    (x.due830.valid && x.filed.all Date.valid && x.reductionApplicationDue.valid &&
      x.writtenPenaltyAbatementApplicationFiledWithBoard.all Date.valid)
    "Supply valid statement and abatement dates." (statementAmount x)

def boardStatementLaw (x : BoardStatement) : Outcome AdditionalEnrollment → Prop :=
  recordLaw (statementFailure x)
    (x.due830.valid ∧ x.reductionApplicationDue.valid ∧
     (∀ d, x.filed = some d → d.valid) ∧
     (∀ d, x.writtenPenaltyAbatementApplicationFiledWithBoard = some d → d.valid))
    "Supply valid statement and abatement dates." (additionalEnrollmentLaw x)

theorem boardStatement_agrees (x : BoardStatement) (y : Outcome AdditionalEnrollment) :
    boardStatementRun x = y ↔ boardStatementLaw x y := by
  apply record_agrees
  · exact statementFailure_agrees x
  · cases x.filed <;> cases x.writtenPenaltyAbatementApplicationFiledWithBoard <;> simp <;> grind
  · exact statementAmount_agrees x

def lateStatement : BoardStatement :=
  ⟨boardValueExample,9000,true,⟨2021,3,1⟩,some ⟨2021,3,3⟩,true,false,false,false,
    true,true,true,some ⟨2025,7,1⟩,⟨2025,7,1⟩⟩

def statementPenalty : Rule := rule boardStatementLaw boardStatementRun boardStatement_agrees lateStatement

theorem abatement_requires_a_timely_writing :
    boardStatementRun lateStatement = .ordinary ⟨9000,90000,true⟩ ∧
    boardStatementRun {lateStatement with writtenPenaltyAbatementApplicationFiledWithBoard := none} =
      .ordinary ⟨9000,90000,false⟩ := by decide +kernel

end TaxLaw.CheckCalifornia
