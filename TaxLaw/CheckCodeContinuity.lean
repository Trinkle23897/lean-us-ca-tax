import TaxLaw.CheckCodeUsage

namespace TaxLaw.CheckCodeContinuity
open CodeConstructionLaw StatutoryCheck CheckCodeUsage

def commencement : California.Date := ⟨1941,2,1⟩

def continuity : Preliminary → String × List (Judgment ConstructionEffect)
  | .actTitle => ("1",[.enacted .namedRevenueAndTaxationCode])
  | .existingProvision statute subject substantiallySame =>
    ("2",[given (statute && subject && substantiallySame) false .restatedAndContinued])
  | .officeAtCommencement incumbent repealed continuation =>
    ("3",[given (continuation && incumbent && repealed) false .retainFormerTenure])
  | .pendingProceeding commenced accrued conformingProcedurePossible =>
    ("4",[given (commenced || accrued) false .accruedOrPendingUnaffected,
          given conformingProcedurePossible false .procedureMustConformToExtentPossible])
  | .generalProvisions contrary =>
    ("5",[given true contrary .followingGeneralProvisionsGovern])
  | .codeHeadings listed => ("6",[given listed false .headingHasNoInterpretiveEffect])
  | .deputyMayAct vested deputy authorized personal =>
    ("7",[given (vested && (authorized || deputy)) personal .delegateMayExerciseOrPerform])
  | .incorporatedLaw ref => ("9",[given ref false .amendmentsAndAdditionsNowOrLaterIncluded])
  | .informality taxes formality overdue =>
    ("24",[given (taxes && (overdue || formality)) false .theseGroundsCannotInvalidate])
  | .ordinaryMail notice express => ("25",[given notice express .mayUseCivilProcedureMailService])
  | .unseveredRemainder invalid =>
    ("26",[given invalid false .restAndOtherApplicationsUnaffected])
  | .codeCommencement originalOrSession53 => ("27",[given originalOrSession53 false (.starts commencement)])
  | .chooseCounty authorized special =>
    ("29",[given authorized special .mayCommenceAndProsecuteInChosenCounty])
  | .sisterState lawfullyImposed reciprocal =>
    ("30",[given (reciprocal && lawfullyImposed) false .courtsMustRecognizeAndEnforce])
  | .sueAcrossStates division part official dueToCalifornia collectingReciprocalStatesTax certificate =>
    let barred := division == 2 && [8,9].contains part
    ("31",[given (official && dueToCalifornia) barred .outwardSuitAuthorized,
           given collectingReciprocalStatesTax barred .inwardSuitAuthorized,
           given certificate barred .authorityConclusivelyEstablished])
  | .certifiedMail required registered certified =>
    ("36",[given (required && (certified || registered)) false .mailMethodSatisfied])

theorem provisions (x : Preliminary) : continuity x = express (preliminary x) := by
  cases x <;> simp [continuity,commencement,express,preliminary,sentence,decidePlan,clause,judge,
    given,Construction.registeredIncludes] <;> grind

def Law (k : String) (x : Preliminary) (y : Outcome (List (Judgment ConstructionEffect))) : Prop :=
  y = answer k (express (preliminary x))

theorem agrees (k : String) (x : Preliminary) (y) :
    answer k (continuity x) = y ↔ Law k x y := by rw [provisions]; exact eq_comm

def provision (k : String) (sample : Preliminary) : Rule :=
  rule (Law k) (fun x => answer k (continuity x)) (agrees k) sample

/-- Fix the date from §27 rather than asking whether §4 was in force. -/
structure Pending where
  commencementOfAction : Option California.Date
  rightAccrued : Option California.Date
  procedurePossible : Bool
  deriving Repr, Lean.FromJson, Lean.ToJson

def prior (d : Option California.Date) := d.any (fun date => date.stamp < commencement.stamp)
def invalid : Outcome (List (Judgment ConstructionEffect)) := .needs "Check the civil dates."

def action (x : Pending) :=
  if !(x.commencementOfAction.all California.Date.valid && x.rightAccrued.all California.Date.valid)
  then invalid
  else answer "4" (continuity (.pendingProceeding (prior x.commencementOfAction)
    (prior x.rightAccrued) x.procedurePossible))

def Preexisting (x : Pending) : Prop :=
  ∃ d, (x.commencementOfAction = some d ∨ x.rightAccrued = some d) ∧ d.stamp < 19410201

theorem prior_right (x : Pending) :
    (prior x.commencementOfAction || prior x.rightAccrued) ↔ Preexisting x := by
  cases a : x.commencementOfAction <;> cases d : x.rightAccrued <;>
    simp [prior,commencement,Preexisting,California.Date.stamp,a,d] <;> grind

def Section4 (x : Pending) (v : Outcome (List (Judgment ConstructionEffect))) : Prop :=
  let valid := x.commencementOfAction.all California.Date.valid && x.rightAccrued.all California.Date.valid
  (¬valid ∧ v = invalid) ∨
  (valid ∧ ∃ preserved : Bool, (preserved ↔ Preexisting x) ∧
    v = .ordinary [given preserved false .accruedOrPendingUnaffected,
        given x.procedurePossible false .procedureMustConformToExtentPossible])

theorem action_agrees (x : Pending) (v) : action x = v ↔ Section4 x v := by
  have normal (a b c : Bool) : answer "4" (continuity (.pendingProceeding a b c)) =
      .ordinary [given (a || b) false .accruedOrPendingUnaffected,
        given c false .procedureMustConformToExtentPossible] := by
    cases a <;> cases b <;> cases c <;> rfl
  simp only [action,normal,Section4,← prior_right,← Bool.eq_iff_iff,exists_eq_left]
  grind

def pending : Rule := rule Section4 action action_agrees ⟨some ⟨1941,1,31⟩,none,true⟩

end TaxLaw.CheckCodeContinuity
