import TaxLaw.SingleRuleBinding
import TaxLaw.AnnualGeneration
import TaxLaw.LaterOperators
import TaxLaw.OilAccounts
import TaxLaw.PortAssessment
import TaxLaw.RegulatoryFunds

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive RecordedSurchargesQuestion where
  | externalCA43002 («relevantHealthSafetyLawDefinition» : Bool) («internalExpressOverride» : Bool)
  | agencyCA43010_1 («feeSection» : Nat)
  | agencyCA43010 («feeSection» : Nat)
  | directorCA43011_1 («feeSection» : Nat)
  | directorCA43011 («feeSection» : Nat)
  | registerCA43101 («hsc25118» : Bool) («subject105190Or25205_2Or5Or6Or25» : Bool)
  | omissionsCA43602 («refusedRequiredOffenses» : Nat)
  | ordinaryCA43605 («conviction» : Bool) («noSpecialPunishment» : Bool)
  | felonyCA43606 («felonyConviction» : Bool) («noSpecialPunishment» : Bool)
  | definitionCA43801 («explicitHereOr55001» : Bool)
  | meaningCA44002 («applicable71200» : Bool) («expressOverride» : Bool)
  | registerCA44004 («person55002» : Bool) («subject71215» : Bool)
  | insteadCA44006 («authorized» : Bool) («periodEnd» : Date) («eachVoyageAndRequiredCallListed» : Bool)
  | externalCA45002 («chapter2PRC40100» : Bool) («expresslySuperseded» : Bool)
  | solidCA45051 («d» : Date) («fullySubjectPRC48000» : Bool) («ownerNoticeParticipating» : Bool) («wholeTons» : Nat)
  | registerCA45101 («landfillOperator» : Bool) («needsPRC44001Permit» : Bool)
  | omissionsCA45951 («refusedRequiredOffenses» : Nat)
  | ordinaryCA45954 («conviction» : Bool) («noSpecialPunishment» : Bool)
  | felonyCA45955 («felonyConviction» : Bool) («noSpecialPunishment» : Bool)
  | prosecuteCA45956 («date» : Date)
  | proprietaryCA45982 («coveredPrivate» : Bool) («isPublicAgency» : Bool) («expressAuthority» : Bool) («validGovernorOrder» : Bool) («publicationScope» : Bool)
  | includedCA55002 («designatedPrivateGovernmentInterstate» : Bool) («us» : Bool) («permitted» : Bool)
  | refusalCA55361 («refusedRequiredOffenses» : Nat)
  | residualCA55364 («conviction» : Bool) («noSpecialPunishment» : Bool)
  | periodCA55365 («date» : Date)
  | previousCA46005 («earlierProceedingOrRight» : Bool) («conformingProceduresPossible» : Bool)
  | bargeCA46007 («listedCommercialCargo» : Bool) («powered» : Bool)
  | barrelsCA46008 («gallons» : Nat)
  | crudeCA46010 («naturalOrUnrefined» : Bool) («condOrNaturalGasoline» : Bool) («statutoryThinningSubstance» : Bool)
  | subjectCA46013 («gov8670_40» : Bool) («gov8670_48» : Bool)
  | terminalCA46017 («qualifyingTransfers» : Bool) («affiliatedPiping» : Bool) («notIntegralTank» : Bool)
  | personsCA46020 («individualOrListedPrivateBody» : Bool) («governmentCorporation» : Bool)
  | productCA46021 («qualifyingLiquidProcessedHydrocarbon» : Bool) («renewableBlend» : Bool) («petroleumBP» : Nat)
  | pipelineCA46022 («pipeline» : Bool) («everTransportsCrudeOrProduct» : Bool)
  | refineryCA46023 («facility» : Bool) («crudeRefinedToListedOutput» : Bool)
  | shipmentCA46025 («physicalTransferOut» : Bool) («evaporatedLostDestroyed» : Bool)
  deriving Repr, ToJson, FromJson

def recordedSurchargesPlan : RecordedSurchargesQuestion → Plan Finding
  | .externalCA43002 a0 a1 =>
    let d : SourceReading.Decision Bool := Environmental.external_43002.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"43002",[[qualified d (a0) a1 rfl]]⟩
  | .agencyCA43010_1 a0 =>
    let d : SourceReading.Decision String := Environmental.agency_43010_1.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"43010.1",[[computed d]]⟩
  | .agencyCA43010 a0 =>
    let d : SourceReading.Decision String := Environmental.agency_43010.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"43010",[[computed d]]⟩
  | .directorCA43011_1 a0 =>
    let d : SourceReading.Decision String := Environmental.director_43011_1.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"43011.1",[[computed d]]⟩
  | .directorCA43011 a0 =>
    let d : SourceReading.Decision String := Environmental.director_43011.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"43011",[[computed d]]⟩
  | .registerCA43101 a0 a1 =>
    let d : SourceReading.Decision Bool := Environmental.register_43101.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"43101",[[predicate d]]⟩
  | .omissionsCA43602 a0 =>
    let d : SourceReading.Decision Nat := Environmental.omissions_43602.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"43602",[[computed d]]⟩
  | .ordinaryCA43605 a0 a1 =>
    let d : SourceReading.Decision (Option (Nat × Nat)) := Environmental.ordinary_43605.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"43605",[[optional d]]⟩
  | .felonyCA43606 a0 a1 =>
    let d : SourceReading.Decision (Option (Nat × Nat)) := Environmental.felony_43606.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"43606",[[optional d]]⟩
  | .definitionCA43801 a0 =>
    let d : SourceReading.Decision Bool := Environmental.definition_43801.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"43801",[[predicate d]]⟩
  | .meaningCA44002 a0 a1 =>
    let d : SourceReading.Decision Bool := Environmental.meaning_44002.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"44002",[[qualified d (a0) a1 rfl]]⟩
  | .registerCA44004 a0 a1 =>
    let d : SourceReading.Decision Bool := Environmental.register_44004.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"44004",[[predicate d]]⟩
  | .insteadCA44006 a0 a1 a2 =>
    let d : SourceReading.Decision (Option (Date × Bool)) := Environmental.instead_44006.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"44006",[[optional d]]⟩
  | .externalCA45002 a0 a1 =>
    let d : SourceReading.Decision Bool := Environmental.external_45002.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"45002",[[qualified d (a0) a1 rfl]]⟩
  | .solidCA45051 a0 a1 a2 a3 =>
    let d : SourceReading.Decision (Option (Nat × Nat)) := Environmental.solid_45051.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"45051",[[optional d]]⟩
  | .registerCA45101 a0 a1 =>
    let d : SourceReading.Decision Bool := Environmental.register_45101.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"45101",[[predicate d]]⟩
  | .omissionsCA45951 a0 =>
    let d : SourceReading.Decision Nat := Environmental.omissions_45951.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"45951",[[computed d]]⟩
  | .ordinaryCA45954 a0 a1 =>
    let d : SourceReading.Decision (Option (Nat × Nat)) := Environmental.ordinary_45954.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"45954",[[optional d]]⟩
  | .felonyCA45955 a0 a1 =>
    let d : SourceReading.Decision (Option (Nat × Nat)) := Environmental.felony_45955.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"45955",[[optional d]]⟩
  | .prosecuteCA45956 a0 =>
    let d : SourceReading.Decision Date := Environmental.prosecute_45956.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"45956",[[computed d]]⟩
  | .proprietaryCA45982 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision (Bool × Bool) := Environmental.proprietary_45982.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"45982",[[computed d]]⟩
  | .includedCA55002 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := Environmental.included_55002.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"55002",[[predicate d]]⟩
  | .refusalCA55361 a0 =>
    let d : SourceReading.Decision Nat := Environmental.refusal_55361.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"55361",[[computed d]]⟩
  | .residualCA55364 a0 a1 =>
    let d : SourceReading.Decision (Option (Nat × Nat)) := Environmental.residual_55364.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"55364",[[optional d]]⟩
  | .periodCA55365 a0 =>
    let d : SourceReading.Decision Date := Environmental.period_55365.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"55365",[[computed d]]⟩
  | .previousCA46005 a0 a1 =>
    let d : SourceReading.Decision (Bool × Bool) := ResourceFee.previous_46005.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"46005",[[computed d]]⟩
  | .bargeCA46007 a0 a1 =>
    let d : SourceReading.Decision Bool := ResourceFee.barge_46007.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"46007",[[qualified d (a0) a1 rfl]]⟩
  | .barrelsCA46008 a0 =>
    let d : SourceReading.Decision (Nat × Nat) := ResourceFee.barrels_46008.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"46008",[[computed d]]⟩
  | .crudeCA46010 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := ResourceFee.crude_46010.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"46010",[[predicate d]]⟩
  | .subjectCA46013 a0 a1 =>
    let d : SourceReading.Decision Bool := ResourceFee.subject_46013.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"46013",[[predicate d]]⟩
  | .terminalCA46017 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := ResourceFee.terminal_46017.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"46017",[[predicate d]]⟩
  | .personsCA46020 a0 a1 =>
    let d : SourceReading.Decision Bool := ResourceFee.persons_46020.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"46020",[[predicate d]]⟩
  | .productCA46021 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := ResourceFee.product_46021.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"46021",[[predicate d]]⟩
  | .pipelineCA46022 a0 a1 =>
    let d : SourceReading.Decision Bool := ResourceFee.pipeline_46022.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"46022",[[predicate d]]⟩
  | .refineryCA46023 a0 a1 =>
    let d : SourceReading.Decision Bool := ResourceFee.refinery_46023.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"46023",[[predicate d]]⟩
  | .shipmentCA46025 a0 a1 =>
    let d : SourceReading.Decision Bool := ResourceFee.shipment_46025.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"46025",[[qualified d (a0) a1 rfl]]⟩

def recordedSurchargesRule := readPlan recordedSurchargesPlan
theorem recordedSurcharges_cases (k : String) (x : RecordedSurchargesQuestion) (v : Judgments Finding) :
    resolve (recordedSurchargesRule k) x = some v ↔ permits (recordedSurchargesRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
