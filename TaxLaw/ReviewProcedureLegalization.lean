import TaxLaw.ReviewProcedureCommon
import TaxLaw.TaxEnforcementProceedings

namespace TaxLaw.ReviewProcedure
open Lean StateProcedureLaw
open California (Date)

inductive Program where
  | general | specialAgricultural
  deriving Repr, ToJson, FromJson

-- Stats. 1987, ch. 1363, §§2–3, pp. 4936–4937, added former RTC
-- §19421 by urgency statute. These endpoints are the original IRCA
-- application deadlines. Special reopenings require their own authority.
def firstImmunityDay : Date := ⟨1987,9,29⟩
def ordinaryLast : Program → Date
  | .general => ⟨1988,5,4⟩
  | .specialAgricultural => ⟨1988,11,30⟩

def ordinaryIRCA (q : LegalizationStatement) (program : Program) : Option Bool := do
  guard (q.statementDate.valid && q.penaltyAssessmentOrCriminalFiling.all Date.valid &&
    q.applicableSectionEffective.all (· == firstImmunityDay) &&
    q.applicableProgramEnds.all (· == ordinaryLast program))
  let dated := {q with
    applicableSectionEffective := some firstImmunityDay, applicableProgramEnds := some (ordinaryLast program)}
  return protectedFacts dated && !dated.limitationReached

structure WageDisclosure where
  facts : LegalizationStatement
  program : Option Program
  specialOrReopenedPeriod : Bool
  deriving Repr, ToJson, FromJson

def historicalProtection (q : WageDisclosure) : Option Bool :=
  if q.specialOrReopenedPeriod then none else
  match q.program with
  | some p => ordinaryIRCA q.facts p
  | none =>
    let general := ordinaryIRCA q.facts .general
    let agricultural := ordinaryIRCA q.facts .specialAgricultural
    if general == agricultural then general else none

def wageDisclosure (q : WageDisclosure) : Findings :=
  let decision := historicalProtection q
  [showIf true (.reference "Former RTC §19421, Stats. 1987 ch. 1363. Protection of disclosed worker facts continues to the applicable limitations cutoff."),
   showIf true (.date firstImmunityDay),
   showIf decision.isSome (.finding "Protected under the original legalization application windows and stated limitations facts" (decision == some true)),
   showIf decision.isNone (.missing "Identify the IRCA program, any special application window and valid dates consistent with the governing statute."),
   showIf (decision == some true) (.barred "Penalty, criminal or civil liability under this part based on those disclosed worker facts."),
   showIf q.facts.procuredOrProducedFalseOrFraudulentIRCADocument (.reference "Liability for procuring or producing a false or fraudulent document is preserved.")]

def statementExample : WageDisclosure := ⟨immigrationWageCase,none,false⟩
def statementRule := ReviewEvidence.rule wageDisclosure statementExample

theorem original_legalization_periods :
    let on := fun d => {statementExample with facts := {immigrationWageCase with statementDate := d}}
    historicalProtection statementExample = some true ∧
    historicalProtection (on ⟨1987,9,28⟩) = some false ∧
    historicalProtection (on firstImmunityDay) = some true ∧
    historicalProtection (on ⟨1988,5,5⟩) = none ∧
    historicalProtection {(on ⟨1988,5,5⟩) with program := some .general} = some false ∧
    historicalProtection {(on ⟨1988,11,30⟩) with program := some .specialAgricultural} = some true ∧
    ordinaryIRCA {immigrationWageCase with
      eddIndependentlyDiscovered := true, withheldPitAndDisabilityWithoutRemittance := true} .general =
      some false := by decide +kernel
end TaxLaw.ReviewProcedure
