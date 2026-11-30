import TaxLaw.SingleRuleBinding
import TaxLaw.AssessmentError
import TaxLaw.BusinessProperty
import TaxLaw.DescriptionOrder
import TaxLaw.EscapeDates
import TaxLaw.EscapeValue
import TaxLaw.MapEvidence

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive RecordedRollQuestion where
  | fallbackCA1252 («countySupplied» : Bool) («assessorApplied» : Bool) («costs» : Nat)
  | generalFundCA1253 («countySupplied» : Bool) («assessorApplied» : Bool) («costs» : Nat)
  | privateLandCA1255 («privateOwnedOrClaimedInCounty» : Bool) («legallyDescribedInMaps» : Bool)
  | officerBondCA1361 («willfulFailureOrNeglect» : Bool) («causedMissedAssessment» : Bool) («lostTax» : Nat)
  | taxpayerAffidavitCA1362 («taxpayer» : Bool) («knowledge» : Bool) («requiredAllegationAndBestDescription» : Bool)
  | forfeitCA1366 («failedRoll» : Bool) («failedStatisticalStatement» : Bool)
  | byfederalCA322 («survey» : Bool) («coordinates» : Bool) («acreage» : Bool)
  | bygrantCA323 («grant» : Bool) («boundaries» : Bool) («name» : Bool) («divisionsAndAcres» : Bool)
  | bycityCA324 («name» : Bool) («system» : Bool)
  | byofficialCA325 («adopted» : Bool) («identifiers» : Bool)
  | byunofficialCA326 («furnished» : Bool) («sufficient» : Bool) («filed» : Bool)
  | digitalCA327_1 («majorityOrder» : Bool) («digitalRecorded» : Bool)
  | subdivideCA327_5 («residential» : Bool) («finalRecorded» : Bool) («waiver» : Bool) («proofGiven» : Bool)
  | byotherCA328 («enough» : Bool) («locality» : Bool) («acreEstimate» : Bool)
  | localAgencyCA412 («countyOfEquipment» : String) («office» : String)
  | duplicateCA443_1 («timelyInDuplicate» : Bool) («requestedCategoryValues» : Bool) («year» : Nat)
  | costCA445 («requested» : Bool) («known» : Bool) («obtainableFromRecords» : Bool)
  | protectedInfoCA451 («requestedOrInStatement» : Bool) («section408Exception» : Bool)
  | countyOathCA453 («foundInCounty» : Bool)
  | cannotCombineCA455 («anyTaxDefault» : Bool) («revertedAcreageMapActAndLocal» : Bool)
  | mustCiteCA457 («neglect» : Bool) («elapsedDays» : Nat) («service» : Option Date)
  | parcelLimitCA458 («courtFindsSurveyNeeded» : Bool)
  | surveyLienCA459 («surveyCost» : Nat) («courtApproved» : Bool)
  | estimateAbsentCA460 («unknownOrAbsent» : Bool) («listedByAnother» : Bool)
  | falseStatementCA461 («willful» : Bool) («knownFalse» : Bool) («unswornAuthorizedOrRequiredTaxBasis» : Bool)
  | courtOrderAvailableCA468 («requested» : Bool) («requiredInfoOrRecords» : Bool) («failed» : Bool)
  | wrongfullyLowCA502 («coveredPersonal» : Bool) («willfulToEvade» : Bool) («causedUndervaluation» : Bool)
  | lowAssessmentCA531_9 («ordinance» : Bool) («taxCents» : Nat) («administrationCents» : Nat)
  | cannotEnjoinCA4807 («coveredPropertyCollection» : Bool) («bankruptcy» : Bool)
  | disabledVeteranCA4831_1 («assessed» : Date) («repair» : Date)
  | ownerClericalCA4831_5 («auditedNonTaxOrSubstantiallyHigh» : Bool) («afterDelivery» : Bool) («within532Terms» : Bool) («certified» : Bool)
  | smallClericalCA4832_1 («auditorError» : Bool) («shortage» : Nat) («choseCancel» : Bool)
  | controllerDeadlineCA4832 («auditorClerical» : Bool) («reportOrSummarySent» : Bool)
  | clericalDelinquentCA4834_5 («defect» : Bool) («disposed» : Bool)
  | consentNecessaryCA4835 («unpaidBefore» : Nat) («unpaidAfter» : Nat)
  | dateAndChangeCA4837 («date» : Date) («kind» : String)
  deriving Repr, ToJson, FromJson

def recordedRollPlan : RecordedRollQuestion → Plan Finding
  | .fallbackCA1252 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := EscapeRoll.fallback.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"1252",[[predicate d]]⟩
  | .generalFundCA1253 a0 a1 a2 =>
    let d : SourceReading.Decision Nat := EscapeRoll.generalFund.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"1253",[[computed d]]⟩
  | .privateLandCA1255 a0 a1 =>
    let d : SourceReading.Decision Bool := EscapeRoll.privateLand.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"1255",[[qualified d (a0) a1 rfl]]⟩
  | .officerBondCA1361 a0 a1 a2 =>
    let d : SourceReading.Decision Nat := EscapeRoll.officerBond.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"1361",[alternative d (a0 && a1) (a2) (0) rfl]⟩
  | .taxpayerAffidavitCA1362 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := EscapeRoll.taxpayerAffidavit.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"1362",[[predicate d]]⟩
  | .forfeitCA1366 a0 a1 =>
    let d : SourceReading.Decision Nat := EscapeRoll.forfeit.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"1366",[alternative d (a0 || a1) (1000) (0) rfl]⟩
  | .byfederalCA322 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := EscapeRoll.byfederal.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"322",[[predicate d]]⟩
  | .bygrantCA323 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := EscapeRoll.bygrant.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"323",[[predicate d]]⟩
  | .bycityCA324 a0 a1 =>
    let d : SourceReading.Decision Bool := EscapeRoll.bycity.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"324",[[predicate d]]⟩
  | .byofficialCA325 a0 a1 =>
    let d : SourceReading.Decision Bool := EscapeRoll.byofficial.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"325",[[predicate d]]⟩
  | .byunofficialCA326 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := EscapeRoll.byunofficial.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"326",[[predicate d]]⟩
  | .digitalCA327_1 a0 a1 =>
    let d : SourceReading.Decision Bool := EscapeRoll.digital.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"327.1",[[predicate d]]⟩
  | .subdivideCA327_5 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := EscapeRoll.subdivide.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"327.5",[[predicate d]]⟩
  | .byotherCA328 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := EscapeRoll.byother.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"328",[[predicate d]]⟩
  | .localAgencyCA412 a0 a1 =>
    let d : SourceReading.Decision Bool := EscapeRoll.localAgency.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"412",[[predicate d]]⟩
  | .duplicateCA443_1 a0 a1 a2 =>
    let d : SourceReading.Decision (Option Date) := EscapeRoll.duplicate.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"443.1",[[optional d]]⟩
  | .costCA445 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := EscapeRoll.cost.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"445",[[predicate d]]⟩
  | .protectedInfoCA451 a0 a1 =>
    let d : SourceReading.Decision Bool := EscapeRoll.protectedInfo.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"451",[[qualified d (a0) a1 rfl]]⟩
  | .countyOathCA453 a0 =>
    let d : SourceReading.Decision String := EscapeRoll.countyOath.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"453",[[computed d]]⟩
  | .cannotCombineCA455 a0 a1 =>
    let d : SourceReading.Decision Bool := EscapeRoll.cannotCombine.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"455",[[qualified d (a0) a1 rfl]]⟩
  | .mustCiteCA457 a0 a1 a2 =>
    let d : SourceReading.Decision (Bool × Option Date) := EscapeRoll.mustCite.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"457",[[computed d]]⟩
  | .parcelLimitCA458 a0 =>
    let d : SourceReading.Decision String := EscapeRoll.parcelLimit.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"458",[[computed d]]⟩
  | .surveyLienCA459 a0 a1 =>
    let d : SourceReading.Decision (Nat × Nat) := EscapeRoll.surveyLien.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"459",[[computed d]]⟩
  | .estimateAbsentCA460 a0 a1 =>
    let d : SourceReading.Decision Bool := EscapeRoll.estimateAbsent.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"460",[[qualified d (a0) a1 rfl]]⟩
  | .falseStatementCA461 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := EscapeRoll.falseStatement.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"461",[[predicate d]]⟩
  | .courtOrderAvailableCA468 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := EscapeRoll.courtOrderAvailable.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"468",[[predicate d]]⟩
  | .wrongfullyLowCA502 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := EscapeRoll.wrongfullyLow.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"502",[[predicate d]]⟩
  | .lowAssessmentCA531_9 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := EscapeRoll.lowAssessment.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"531.9",[[predicate d]]⟩
  | .cannotEnjoinCA4807 a0 a1 =>
    let d : SourceReading.Decision (Bool × Bool) := RollRepair.cannotEnjoin.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"4807",[[computed d]]⟩
  | .disabledVeteranCA4831_1 a0 a1 =>
    let d : SourceReading.Decision Bool := RollRepair.disabledVeteran.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"4831.1",[[predicate d]]⟩
  | .ownerClericalCA4831_5 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := RollRepair.ownerClerical.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"4831.5",[[predicate d]]⟩
  | .smallClericalCA4832_1 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := RollRepair.smallClerical.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"4832.1",[[predicate d]]⟩
  | .controllerDeadlineCA4832 a0 a1 =>
    let d : SourceReading.Decision Bool := RollRepair.controllerDeadline.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"4832",[[qualified d (a0) a1 rfl]]⟩
  | .clericalDelinquentCA4834_5 a0 a1 =>
    let d : SourceReading.Decision Bool := RollRepair.clericalDelinquent.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"4834.5",[[qualified d (a0) a1 rfl]]⟩
  | .consentNecessaryCA4835 a0 a1 =>
    let d : SourceReading.Decision Bool := RollRepair.consentNecessary.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"4835",[[predicate d]]⟩
  | .dateAndChangeCA4837 a0 a1 =>
    let d : SourceReading.Decision (Date × String) := RollRepair.dateAndChange.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"4837",[[computed d]]⟩

def recordedRollRule := readPlan recordedRollPlan
theorem recordedRoll_cases (k : String) (x : RecordedRollQuestion) (v : Judgments Finding) :
    resolve (recordedRollRule k) x = some v ↔ permits (recordedRollRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
