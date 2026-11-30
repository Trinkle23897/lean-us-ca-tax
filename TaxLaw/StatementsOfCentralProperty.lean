import TaxLaw.CaliforniaCentralAssessment
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

inductive StatementArea where
  | development | specificOperating | nonunitary
  deriving Repr, DecidableEq, ToJson, FromJson
structure StatementContest where
  priorTenPercentAdded : Bool
  installmentTwoDue : Date
  refundClaim : Option Date
  superiorCourtFiling : Option Date
  subsequentSameTypeRequest : Bool
  subsequentAssessment : Date
  finalDecision : Option Date
  deriving Repr, ToJson, FromJson
def pendingStatementSuit (p : StatementContest) :=
  let claim := p.refundClaim.any (fun d => Procedure.withinMonths p.installmentTwoDue 3 d)
  let filed := p.refundClaim.any (fun c => p.superiorCourtFiling.any (Procedure.withinMonths c 12))
  BoardRoll.suspended p.priorTenPercentAdded claim filed p.subsequentSameTypeRequest
    (p.subsequentAssessment.stamp>p.installmentTwoDue.stamp)
    (p.finalDecision.any (fun f => p.subsequentAssessment.year>f.year && p.subsequentAssessment.stamp>f.stamp))
structure BoardStatement where
  year : Nat
  relatedStateProperty : Bool
  requested : Bool
  request : Date
  oathPrescribedFiled : Bool
  corporation : Bool
  officer : Bool
  directorDesignatedEmployeeOrAgentWriting : Bool
  part : StatementArea
  orderOnMinutesAndCause : Bool
  extraordinaryPrevention : Bool
  extension : Nat
  further : Nat
  closed : List Date
  filed : Option Date
  asOf : Date
  evasionOrWillfulFailure : Bool
  unitDollars : Nat
  allocatedMissingDollars : Nat
  missedNonunitaryDollars : Nat
  estimatedDollars : Nat
  disputed : Option StatementContest
  subscriberChangeMailed : Option Date
  reductionDue : Date
  abatementApplication : Option Date
  boardAcceptsCauseAndOrdinaryCare : Bool
  willfulNeglect : Bool
  deriving Repr, ToJson, FromJson
def missingStatementPart (x : BoardStatement) : BoardRoll.Missing :=
  let relevant := match x.part with
    | .development => x.unitDollars
    | .specificOperating => x.allocatedMissingDollars
    | .nonunitary => x.missedNonunitaryDollars
  ⟨x.request,x.part == .development,x.orderOnMinutesAndCause,x.extraordinaryPrevention,x.extension,
    x.further,x.closed,x.filed,x.evasionOrWillfulFailure,relevant,x.estimatedDollars,
    x.disputed.any pendingStatementSuit,x.abatementApplication.any (fun d => d.stamp≤x.reductionDue.stamp) &&
      x.boardAcceptsCauseAndOrdinaryCare && !x.willfulNeglect && !x.evasionOrWillfulFailure⟩
def centralStatementDue (x : BoardStatement) : Option Date := do
  guard (x.request.valid && BoardRoll.canExtend (x.part == .development)
    x.orderOnMinutesAndCause x.extraordinaryPrevention x.extension x.further)
  let base := if x.request.year<x.year then Date.mk x.year 3 1 else California.Statute.plusDays 60 x.request
  Returns.following (California.Statute.plusDays (x.extension+x.further) base) x.closed
def stateStatementRows (src : String) (x : BoardStatement) : Plan RegionalEffect :=
  let required := x.requested && x.relatedStateProperty
  let signed := !x.corporation || x.officer || x.directorDesignatedEmployeeOrAgentWriting
  let p := missingStatementPart x
  let deadline := centralStatementDue x
  let extended := required && x.extension>0 && deadline.isSome
  let late := required && deadline.any (fun d => x.asOf.stamp>d.stamp && !(signed && x.oathPrescribedFiled &&
    x.filed.any (fun f => f.valid && f.stamp≤d.stamp)))
  let impose := late && !p.sameIssueSuspension830c5
  let ordinary := impose && !x.evasionOrWillfulFailure
  let amount := BoardRoll.addition p
  let change := x.subscriberChangeMailed.getD ⟨x.year,1,1⟩
  let april := change.stamp≥x.year*10000+401 && change.stamp≤x.year*10000+501
  match src with
  | "826" => ⟨src,[regionalRow required "Submit prescribed statement for property owned, claimed, possessed, used, controlled or managed.",
      parcelTest (required && x.oathPrescribedFiled),parcelTest (required && x.corporation && signed)]⟩
  | "830.1" => ⟨src,[deadlineOptionRow required deadline,
      parcelTest (extended && x.part == .development),parcelTest (extended && x.part == .specificOperating),
      parcelTest (extended && x.part == .nonunitary),parcelTest (extended && x.further>0)]⟩
  | _ => ⟨src,[deadlineOptionRow (required && x.request.year<x.year) deadline,
      deadlineOptionRow (required && x.request.year≥x.year) deadline,
      regionalRow impose "Add to assessment full value before relief.",
      regionalAmount (ordinary && x.part == .development) amount,
      regionalRow (ordinary && x.part == .specificOperating) "Add to unit value." ++ regionalAmount (ordinary && x.part == .specificOperating) amount,
      regionalAmount (ordinary && x.part == .nonunitary) amount,regionalAmount (impose && x.evasionOrWillfulFailure) amount,
      regionalRow (required && p.sameIssueSuspension830c5) "Further penalties suspended for same disputed data type.",
      regionalRow april "File statement corrected for affected rate areas." ++ dueOn april ⟨x.year,5,30⟩,
      dueOn (change.year == x.year && change.stamp>x.year*10000+501) (California.Statute.plusDays 60 change),
      regionalRow (impose && x.filed.any (fun d => d.stamp>x.year*10000+630)) "May enroll penalty next fiscal year.",
      regionalRow (impose && p.timelyAbatementWithBoardFinding) "BOE must abate in whole or part."]⟩
def generationStatement : BoardStatement :=
  ⟨2025,true,true,⟨2024,12,15⟩,true,true,false,true,.development,true,true,45,15,[],
   some ⟨2025,7,10⟩,⟨2025,8,1⟩,false,250000000,605000,720000,255000000,none,some ⟨2025,5,1⟩,
   ⟨2025,7,21⟩,some ⟨2025,7,15⟩,true,false⟩
theorem timely_state_unit_extension :
    (centralStatementDue generationStatement).isSome = true ∧
    centralStatementDue {generationStatement with part := .specificOperating} = none ∧
    BoardRoll.addition (missingStatementPart generationStatement) = 2000000000 := by decide +kernel

inductive BoardAudience where
  | countyAssessor | authorizedAuditorAssessorStaff | authorizedEnforcementJuryState | correspondingTaxOfficial | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure BoardRecords where
  map326 : Bool
  statementOrRequiredInformation : Bool
  preparedOrKeptByRequirement : Bool
  audience : BoardAudience
  assessmentData : Bool
  restriction38706 : Bool
  resolutionCountyOrCityPreparingRoll : Bool
  interstateCompanyOperatingThere : Bool
  reciprocalAgreementWritten : Bool
  requestWrittenForSpecifiedItems : Bool
  taxUseSecrecyNeedAndSafeguards : Bool
  requestedConfidential : Bool
  transmitted : Bool
  deriving Repr, ToJson, FromJson
def boardRecordRows (src : String) (x : BoardRecords) : Plan RegionalEffect :=
  let b := !x.map326
  let assessor := x.audience == .countyAssessor
  let county := assessor || x.audience == .authorizedAuditorAssessorStaff
  let interstate := x.audience == .correspondingTaxOfficial
  let other := interstate && x.interstateCompanyOperatingThere && x.reciprocalAgreementWritten &&
    x.requestWrittenForSpecifiedItems && x.taxUseSecrecyNeedAndSafeguards
  let notify := b && x.requestedConfidential && (county || interstate)
  ⟨src,[regionalRow (b && x.statementOrRequiredInformation) "Board and (c) recipients maintain secrecy subject to statutory disclosures." ++
      regionalRow (b && !x.preparedOrKeptByRequirement) "Outside public inspection.",
    regionalRow x.map326 "326 map excepted.",
    regionalRow (b && !x.restriction38706 && assessor && x.assessmentData) "May furnish assessment data." ++
      regionalRow (b && !x.restriction38706 && county && x.resolutionCountyOrCityPreparingRoll) "Permit examination of records.",
    regionalRow (b && x.audience == .authorizedEnforcementJuryState) "Disclose, abstract or allow access within authorization.",
    regionalRow (b && other) "May exchange specified interstate assessment data. Subject may inspect request and materials in Sacramento.",
    regionalRow notify "Promptly identify requester and describe request to assessee." ++
      regionalRow (notify && x.transmitted) "Simultaneously identify recipient and describe information sent."]⟩
end TaxLaw.StateProcedureLaw
