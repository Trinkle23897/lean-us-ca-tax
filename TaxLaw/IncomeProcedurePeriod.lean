import TaxLaw.ExpatriatedEntity
namespace TaxLaw.TaxableYear
open SourceReading Procedure Merchants Lean
structure Variation where
  dates : Conform.Dates
  changedSection : Nat
  classificationAndApplicableVersionsConfirmed : Bool
  deriving Repr,ToJson,FromJson
def laterYear (sectionNo : Nat) :=
  (19023 ≤ sectionNo && sectionNo ≤ 19027) || sectionNo == 19136 ||
    (19142 ≤ sectionNo && sectionNo ≤ 19151)
def temporalTest (x : Variation) : Bool :=
  let d := x.dates
  if laterYear x.changedSection then d.specificRule.getD (d.taxableYearStarts.year > d.actEffective.year)
   else Conform.effective false d
theorem priority (x : Variation) (v : Bool) :
  temporalTest {x with dates:={x.dates with specificRule := some v}} = v := by
  simp [temporalTest,Conform.effective]
theorem prepayments (x : Variation) (h : laterYear x.changedSection) (k : x.dates.specificRule = none)
  (m : x.dates.taxableYearStarts.year = x.dates.actEffective.year) : temporalTest x = false := by
  simp [temporalTest,h,k,m]
structure Applicability where
  expressOverride : Bool
  changedListedEstimatedSection : Bool
  procedureLawTemporalCondition : Bool
  deriving Repr,ToJson,DecidableEq
def classify (x : Variation) : Except String Applicability := do
  if !Conform.validDates x.dates || x.dates.taxableYearStarts.year != 2025 ||
     x.changedSection < 18401 || x.changedSection > 19802 || !x.classificationAndApplicableVersionsConfirmed then
      throw "2025 Part 10.2 integral section identifier and reviewed temporal scope required."
  return ⟨x.dates.specificRule.isSome,laterYear x.changedSection,temporalTest x⟩
def hypothetical (number : Nat) (affectsTax : Bool) (special : Option Bool := none) : Variation :=
    ⟨{Conform.october affectsTax with specificRule:=special},number,true⟩
structure NewLaw where
  eligibleNewProgram : Bool
  firstOperativeYear : Bool
  substantialUnintentionalClassNoncompliance : Bool
  filedAndPaidTimelyAsRequired : Bool
  officerRecommendationAndResolutionSatisfied : Bool
  originalElectionEvidence : Bool
def relief (q : NewLaw) :=
 q.eligibleNewProgram && q.firstOperativeYear && q.substantialUnintentionalClassNoncompliance &&
 q.filedAndPaidTimelyAsRequired && q.officerRecommendationAndResolutionSatisfied
def incomeScope : Article "CA:18401" :=
  ⟨onFacts (fun q : Nat × Option Bool => q.2.getD (q.1 == 10 || q.1 == 11))⟩
def meaning : Article "CA:18402" :=
  ⟨direct (fun contextRequiresOtherwise : Bool => !contextRequiresOtherwise)
   (fun _ => "Apply general definitions in chapters 1 of parts 10 and 11.")⟩
def documents : Article "CA:18403" :=
  ⟨direct (fun requiredUnderPITorCompany : Bool => requiredUnderPITorCompany)
    (fun _ => "Deemed required under Part 10.2.")⟩
def reliefClass : Article "CA:18405" :=
  ⟨direct relief (fun q => ("May waive penalties",q.originalElectionEvidence))⟩
def groupElection : Article "CA:18405.1" :=
  ⟨direct (fun q : Bool × Bool => q.1 && !q.2)
    (fun (_election25111DuringLimitations,_alreadyPerfected1988) =>
     "Discretionary perfection. Overlapping group years stay open for consistent adjustments.")⟩
def incomeReturns : Article "CA:18407" :=
  ⟨direct (fun otherwiseProvided : Bool => !otherwiseProvided) (fun _ => "Apply IRC 6011.")⟩
def withholder : Article "CA:18408" :=
  ⟨direct (fun neededOrHelpfulForListedIdentification : Bool => neededOrHelpfulForListedIdentification)
   (fun _ => "FTB may require withholding identification information.")⟩
def machine : Article "CA:18409" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
   let (alreadyRequiredFederally,estateOrTrust,moreDataThanSimilarFederalReturn) := q
   alreadyRequiredFederally && !estateOrTrust && !moreDataThanSimilarFederalReturn)⟩
def irsHolidays : Article "CA:18410" :=
  ⟨onFacts (fun q : Bool × Bool => let (otherLegalHoliday,federal7503) := q
   otherLegalHoliday || federal7503)⟩
def committee : Article "CA:18410.2" :=
  ⟨direct (fun q : Bool × Bool => q.1 && q.2)
   (fun (_fullyExecutedCreditOrGrantAgreementReceived,_notifiedCompliantPublicMeeting) =>
    "Committee approves or rejects by resolution.")⟩
def restatement : Article "CA:18412" :=
  ⟨direct (fun substantiallySameSubjectAndLaw19931231 : Bool => substantiallySameSubjectAndLaw19931231)
    (fun _ => "Continuation including applicable regulations.")⟩
def repeal : Article "CA:18413" :=
  ⟨direct (fun actRightOrProceedingBeforeCoveredRepeal : Bool => actRightOrProceedingBeforeCoveredRepeal)
    (fun _ => "Preserve under prior law.")⟩
def priorPeriod : Article "CA:18414" :=
  ⟨direct (fun q : Bool × Bool => q.1 && q.2)
    (fun (_reliesOnPriorPeriod,_appropriateAndConsistent) => "Use corresponding Part 10 or 11 law for that period.")⟩
def changes : Article "CA:18415" :=
  ⟨direct (fun x : Variation => Conform.validDates x.dates) temporalTest⟩
def lastAddress : Article "CA:18416" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (clearWrittenOrElectronicUpdate,boardHasReasonToBelieveDifferentCurrent) := q
    (!clearWrittenOrElectronicUpdate && !boardHasReasonToBelieveDifferentCurrent, "Sufficient if mailed to last known address."))⟩
def alternativeDelivery : Article "CA:18416.5" :=
  ⟨direct (fun q : Bool × Bool => q.1 && q.2)
    (fun (_authorizedRegulatoryMethod,_properRequest) => "Treat covered communications as US mail prepaid. Mandatory rights warning in taxpayer notification.")⟩
def otherCodes : Article "CA:18417" :=
  ⟨Remedy.references ["BPC 9891","Corp 1502 2204-2206 6210 6810 8210 8810","Corp 2104",
      "Gov 15700-15702.1","Part 10","Part 10.5","Part 10.7","Part 11"]⟩
def independent : Article "CA:19801" :=
  ⟨direct (fun otherStateOfficerOrAgencyDetermination : Bool => otherStateOfficerOrAgencyDetermination)
   (fun _ => "Nonbinding in determination under Part 10, 11 or 10.2.")⟩
def priorCases : Article "CA:19802" :=
  ⟨onFacts (fun x : Nat × Nat × Bool × Bool =>
    let (current,prior,action19382,unpaidDocumentedByListedNoticeOrFinalAssessment) := x
    (current == prior, action19382 && current == prior && unpaidDocumentedByListedNoticeOrFinalAssessment))⟩
end TaxLaw.TaxableYear
