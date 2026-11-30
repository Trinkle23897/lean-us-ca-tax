import TaxLaw.IncomeOffenseElements

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure TrialLocation where
  chapterOffenseOr19715Action : Bool
  defendantCaliforniaResidenceCountiesAtOffense : List String
  defendantCaliforniaPrincipalBusinessCountiesAtOffense : List String
  criminalCharge : Bool
  penal1462_2Or777ChapterCounties : List String
  proposedCounty : String
  deriving Repr, ToJson, FromJson
def localTrialCounties (p : TrialLocation) :=
  let localities := p.defendantCaliforniaResidenceCountiesAtOffense ++
    p.defendantCaliforniaPrincipalBusinessCountiesAtOffense
  if localities.isEmpty then ["Sacramento"] else localities
def penalTrialOption (p : TrialLocation) :=
  p.criminalCharge && p.penal1462_2Or777ChapterCounties.contains p.proposedCounty
def permittedTaxVenue (p : TrialLocation) :=
  p.chapterOffenseOr19715Action && ((localTrialCounties p).contains p.proposedCounty || penalTrialOption p)
def trialLocationRows (src : String) (p : TrialLocation) : Plan Effect :=
  let localities := localTrialCounties p
  let active := p.chapterOffenseOr19715Action
  ⟨src,[
    directRow active "County of defendant's residence or principal business when the offense was committed. Sacramento when neither is in California." ++
      directRow (active && localities.contains p.proposedCounty) p.proposedCounty,
    directRow (active && penalTrialOption p) "Penal Code criminal venue option applies." ++
      directRow (active && penalTrialOption p) p.proposedCounty ++
      directRow (active && !permittedTaxVenue p) "Proposed county is outside these venue alternatives."]⟩
structure ConductInjunction where
  venue : TrialLocation
  ftbRequestsCaliforniaCivilAction : Bool
  conductPenaltySection : Nat
  courtFoundActOrOmission : Bool
  courtFoundReliefAppropriateAgainstRecurrence : Bool
  deriving Repr, ToJson, FromJson
def specifiedActivity (q : ConductInjunction) := [19173,19174,19177,19178].contains q.conductPenaltySection
def injunctionFiledProperly (q : ConductInjunction) :=
  q.ftbRequestsCaliforniaCivilAction && specifiedActivity q && !q.venue.criminalCharge && permittedTaxVenue q.venue
def mayEnjoinConduct (q : ConductInjunction) :=
  injunctionFiledProperly q && q.courtFoundActOrOmission && q.courtFoundReliefAppropriateAgainstRecurrence
def conductReliefRows (src : String) (q : ConductInjunction) : Plan Effect :=
  let target := specifiedActivity q
  ⟨src,[directRow (q.ftbRequestsCaliforniaCivilAction && target)
      "A civil action may be commenced in California's name. Apply section 19707 venue. The court may exercise jurisdiction apart from other state actions." ++
      directRow (injunctionFiledProperly q) q.venue.proposedCounty,
    directRow (mayEnjoinConduct q) "Court may enjoin the specified conduct or any other activity penalized under this part.",
    directRow (target && q.courtFoundActOrOmission) "Finding of past specified conduct.",
    directRow q.courtFoundReliefAppropriateAgainstRecurrence "Finding of appropriateness to prevent recurrence.",
    directRow target "Action or failure to act subject to section 19173, 19174, 19177 or 19178 penalty."]⟩
def defaultTrialPlace : TrialLocation := ⟨true,[],[],false,["Marin"],"Sacramento"⟩
def abusivePromotionCase : ConductInjunction := ⟨defaultTrialPlace,true,19177,true,true⟩
theorem criminal_venue_and_civil_findings :
    let other := {defaultTrialPlace with proposedCounty := "Marin"}
    !permittedTaxVenue other ∧ permittedTaxVenue {other with criminalCharge := true} ∧
    mayEnjoinConduct abusivePromotionCase ∧
    !mayEnjoinConduct {abusivePromotionCase with courtFoundReliefAppropriateAgainstRecurrence := false} ∧
    !mayEnjoinConduct {abusivePromotionCase with conductPenaltySection := 19176} := by decide +kernel

structure LegalizationStatement where
  employerOrAgent : Bool
  requestedByCurrentOrFormerUndocumentedWorker : Bool
  wageOrSimilarDocumentToProveIRCAEligibility : Bool
  partLiabilityAboutWorkerBasedOnDisclosedFacts : Bool
  procuredOrProducedFalseOrFraudulentIRCADocument : Bool
  penaltyAssessmentOrCriminalFiling : Option Date
  eddIndependentlyDiscovered : Bool
  withheldPitAndDisabilityWithoutRemittance : Bool
  statementDate : Date
  applicableSectionEffective : Option Date
  applicableProgramEnds : Option Date
  limitationReached : Bool
  deriving Repr, ToJson, FromJson
def immigrationWindow (x : LegalizationStatement) : Option Bool := do
  let start ← x.applicableSectionEffective
  let stop ← x.applicableProgramEnds
  guard (start.valid && stop.valid && x.statementDate.valid &&
    x.penaltyAssessmentOrCriminalFiling.all Date.valid)
  return start.stamp ≤ x.statementDate.stamp && x.statementDate.stamp ≤ stop.stamp
def preImmigrationCase (x : LegalizationStatement) :=
  x.penaltyAssessmentOrCriminalFiling.any fun d => d.valid && d.stamp < 19870501
def independentEDDCase (x : LegalizationStatement) :=
  x.eddIndependentlyDiscovered && x.withheldPitAndDisabilityWithoutRemittance
def protectedFacts (x : LegalizationStatement) :=
  x.employerOrAgent && x.requestedByCurrentOrFormerUndocumentedWorker &&
    x.wageOrSimilarDocumentToProveIRCAEligibility && x.partLiabilityAboutWorkerBasedOnDisclosedFacts &&
    !x.procuredOrProducedFalseOrFraudulentIRCADocument && !preImmigrationCase x &&
    !independentEDDCase x && immigrationWindow x == some true
def legalizationRows (src : String) (x : LegalizationStatement) : Plan Effect :=
  let protectedCase := protectedFacts x && !x.limitationReached
  ⟨src,[
    directRow protectedCase "Immunity for penalties and criminal or civil violations under this part based on those worker facts.",
    directRow x.procuredOrProducedFalseOrFraudulentIRCADocument "No limit on liability for procurement or production of false or fraudulent statements.",
    directRow (preImmigrationCase x) "Pre-May 1, 1987 assessment or filing excluded.",
    directRow (independentEDDCase x) "Independent EDD discovery of withholding and nonremittance excludes this case.",
    directRow protectedCase "For qualifying statements immunity continues until the applicable statute of limitations tolls the action." ++
      [clause (immigrationWindow x).isNone False
        (.review "Establish the applicable historical section and agricultural or nonagricultural program dates.")]]⟩
def immigrationWageCase : LegalizationStatement :=
  ⟨true,true,true,true,false,none,false,false,⟨1988,4,20⟩,none,none,false⟩
theorem wage_statement_date_and_discovery :
    let w := {immigrationWageCase with
      applicableSectionEffective := some ⟨1987,1,1⟩, applicableProgramEnds := some ⟨1988,5,4⟩}
    protectedFacts w ∧
    !protectedFacts {w with penaltyAssessmentOrCriminalFiling := some ⟨1987,4,30⟩} ∧
    !protectedFacts {w with withheldPitAndDisabilityWithoutRemittance := true, eddIndependentlyDiscovered := true} ∧
    immigrationWindow immigrationWageCase = none := by decide +kernel

structure SuspendedExercise where
  suspension23301 : Bool
  attemptsOrPurportsToExerciseCorporatePowers : Bool
  foreignCorporationForfeiture23301 : Bool
  conductsOrAttemptsCaliforniaIntrastateBusiness : Bool
  insurerOrItsRetainedCorporateCounsel : Bool
  defendingSuspendedCorporationCivilInjuryPropertyOrEconomicLoss : Bool
  concurrentSubrogationContributionOrIndemnityInCorporationsName : Bool
  deriving Repr, ToJson, FromJson
def suspendedCorporateAct (p : SuspendedExercise) :=
  (p.suspension23301 && p.attemptsOrPurportsToExerciseCorporatePowers) ||
    (p.foreignCorporationForfeiture23301 && p.conductsOrAttemptsCaliforniaIntrastateBusiness)
def insurerDefense (p : SuspendedExercise) :=
  p.insurerOrItsRetainedCorporateCounsel && p.defendingSuspendedCorporationCivilInjuryPropertyOrEconomicLoss
def corporateInsurerException (p : SuspendedExercise) :=
  insurerDefense p && p.concurrentSubrogationContributionOrIndemnityInCorporationsName
def insurerActionRows (src : String) (p : SuspendedExercise) : Plan Effect :=
  let penal := suspendedCorporateAct p && !insurerDefense p
  ⟨src,[
    directRow penal "Minimum and maximum fine. Imprisonment up to one year is an alternative or may be combined with the fine." ++
      [clause penal False (.cents 25000),clause penal False (.cents 100000)],
    directRow (corporateInsurerException p) "Insurer or its retained counsel conducting this defense and associated prosecution is excluded." ++
      [clause (suspendedCorporateAct p && insurerDefense p && !corporateInsurerException p) False
        (.review "Check protection of a civil defense standing alone.")],
    directRow true "Insurer's independent defense obligations are preserved."]⟩
def corporationDefenseCase : SuspendedExercise := ⟨true,true,false,false,true,true,true⟩
theorem insurer_defense_and_recoupment :
    corporateInsurerException corporationDefenseCase ∧
    !corporateInsurerException {corporationDefenseCase with insurerOrItsRetainedCorporateCounsel := false} ∧
    suspendedCorporateAct ⟨false,false,true,true,false,false,false⟩ := by decide +kernel
end TaxLaw.StateProcedureLaw
