import TaxLaw.SingleRuleBinding
import TaxLaw.LicenseExempt
import TaxLaw.LicenseRecovery
import TaxLaw.LicenseValue
import TaxLaw.MotorAllocations
import TaxLaw.RailDates
import TaxLaw.RailReassessment
import TaxLaw.RailRoll

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive RecordedTransportQuestion where
  | registrationPeriodCA10705 («day» : Date) («firstOrRenewal» : Date) («designatedEnd» : Date)
  | distributionCA10706 («expiryDesignated» : Bool) («smoothsVolume» : Bool)
  | subjectCA10751 («registrable» : Bool) («permitCoach» : Bool) («localPropertyTax» : Bool) («bank» : Bool)
  | nevadaCA10752_7 («localOrdinanceNevada» : Bool) («dedicatedLocalLawEnforcement2011» : Bool)
  | specialCA10753_5 («assigned5004» : Bool)
  | irpCA10754_1 («subjectIRP» : Bool) («due» : Date) («fee» : Nat)
  | prorationCA10755 («annual» : Nat) («assignedMonths» : Nat)
  | restartCA10756 («prior10781Or10782» : Bool) («ownershipEndsExemption» : Bool)
  | appliesCA10767 («coach» : Bool) («articleOverrides» : Bool)
  | exceptedCA10768 («coach» : Bool) («n» : Nat)
  | lateCA10769 («coachHere» : Bool) («feeDue» : Bool) («paid» : Bool)
  | tribalCA10781_1 («federallyRecognizedOwner» : Bool) («exclusivelyInLands» : Bool) («incidentalWithin» : Bool)
  | ownershipCA10781 («specifiedGovernmentOrForeignConsul» : Bool) («publicCorporation» : Bool) («publicNonprofitFire» : Bool) («onlyFire» : Bool) («onlyAmbulance» : Bool)
  | campusCA10786 («nonprofitCollegeOwner» : Bool) («students» : Nat) («acres» : Nat) («institutionFire» : Bool) («primarilyOwnRoads» : Bool)
  | airPatrolCA10787 («patrolOperates» : Bool) («federalTransfer» : Bool) («restrictedUse» : Bool) («requiredReturn» : Bool)
  | receiptCA10852 («payment» : Bool) («identifiesVehicle» : Bool)
  | delinquentCA10853 («coach» : Bool) («highway» : Bool) («paid» : Bool)
  | dishonorCA10854_1 («unpaidFirst» : Bool) («charge» : Nat) («redeposits» : Nat)
  | codePenaltyCA10854 («coach» : Bool) («late» : Bool) («vehicleCode9554Amount» : Nat)
  | repossessedCA10857 («due» : Date) («possession» : Date) («paid» : Date) («legalOwner» : Bool)
  | lienCA10876 («dueUnpaid» : Bool) («vehicleConcerned» : Bool) («anyVehicleSameOwner» : Bool) («fee» : Nat) («penalty» : Nat)
  | remedyCA10877 («amountDue» : Bool) («notTransferredToFTB» : Bool)
  | errorCA10901 («erroneousAmount» : Nat) («paid» : Date) («timelyClaim» : Option Date) («discovered» : Bool)
  | agencyCA10951 («delegated10878» : Bool)
  | staffCA10952 («necessary» : Bool)
  | coachGeneralCA11003_1 («trailer10751» : Bool) («collected» : Nat)
  | cityExclusionCA11005_2 («b1» : Bool) («receives97_3» : Bool) («receives56842_2» : Bool)
  | electionCA11005_5 («paid» : Date) («lastElection» : Option Date)
  | personCA11204 («listedPrivatePerson» : Bool) («groupActsAsUnit» : Bool)
  | classCA11206 («aarCodeUnderUMLER» : String)
  | inLieuCA11252 («levied» : Bool) («carOrAppurtenance» : Bool) («stateOrLocalAdValorem» : Bool)
  | reportTimeCA11272 («year» : Nat) («timelyWriting» : Bool) («cause» : Bool) («grantDays» : Nat)
  | valueCA11291 («total» : Nat) («fixedLocationServiceItems» : Nat)
  | estimateCA11311 («neglectedOrRefused» : Bool) («year» : Nat) («availableEstimate» : Nat)
  | serviceCA11312 («writtenEstimateAndAssessment» : Bool) («personal» : Bool) («mailed1013RecordAddress» : Bool)
  | redetermineCA11314 («dissatisfied» : Bool) («reportOrOtherAvailableData» : Bool)
  deriving Repr, ToJson, FromJson

def recordedTransportPlan : RecordedTransportQuestion → Plan Finding
  | .registrationPeriodCA10705 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := LicenseFees.registrationPeriod_10705.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"10705",[[predicate d]]⟩
  | .distributionCA10706 a0 a1 =>
    let d : SourceReading.Decision Bool := LicenseFees.distribution_10706.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"10706",[[predicate d]]⟩
  | .subjectCA10751 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := LicenseFees.subject_10751.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"10751",[[predicate d]]⟩
  | .nevadaCA10752_7 a0 a1 =>
    let d : SourceReading.Decision Bool := LicenseFees.nevada_10752_7.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"10752.7",[[predicate d]]⟩
  | .specialCA10753_5 a0 =>
    let d : SourceReading.Decision (Option Nat) := LicenseFees.special_10753_5.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"10753.5",[[optional d]]⟩
  | .irpCA10754_1 a0 a1 a2 =>
    let d : SourceReading.Decision (Option (Nat × Nat)) := LicenseFees.irp_10754_1.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"10754.1",[[optional d]]⟩
  | .prorationCA10755 a0 a1 =>
    let d : SourceReading.Decision Nat := LicenseFees.proration_10755.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"10755",[[computed d]]⟩
  | .restartCA10756 a0 a1 =>
    let d : SourceReading.Decision Bool := LicenseFees.restart_10756.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"10756",[[predicate d]]⟩
  | .appliesCA10767 a0 a1 =>
    let d : SourceReading.Decision Bool := LicenseFees.applies_10767.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"10767",[[qualified d (a0) a1 rfl]]⟩
  | .exceptedCA10768 a0 a1 =>
    let d : SourceReading.Decision Bool := LicenseFees.excepted_10768.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"10768",[[predicate d]]⟩
  | .lateCA10769 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := LicenseFees.late_10769.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"10769",[[qualified d (a0 && a1) a2 rfl]]⟩
  | .tribalCA10781_1 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := LicenseFees.tribal_10781_1.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"10781.1",[[predicate d]]⟩
  | .ownershipCA10781 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision Bool := LicenseFees.ownership_10781.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"10781",[[predicate d]]⟩
  | .campusCA10786 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision Bool := LicenseFees.campus_10786.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"10786",[[predicate d]]⟩
  | .airPatrolCA10787 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := LicenseFees.airPatrol_10787.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"10787",[[predicate d]]⟩
  | .receiptCA10852 a0 a1 =>
    let d : SourceReading.Decision Bool := LicenseFees.receipt_10852.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"10852",[[qualified d (a0) a1 rfl]]⟩
  | .delinquentCA10853 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := LicenseFees.delinquent_10853.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"10853",[[qualified d (!a0 && a1) a2 rfl]]⟩
  | .dishonorCA10854_1 a0 a1 a2 =>
    let d : SourceReading.Decision (Nat × Bool) := LicenseFees.dishonor_10854_1.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"10854.1",[[computed d]]⟩
  | .codePenaltyCA10854 a0 a1 a2 =>
    let d : SourceReading.Decision Nat := LicenseFees.codePenalty_10854.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"10854",[alternative d (!a0 && a1) (a2) (0) rfl]⟩
  | .repossessedCA10857 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := LicenseFees.repossessed_10857.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"10857",[[predicate d]]⟩
  | .lienCA10876 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision Nat := LicenseFees.lien_10876.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"10876",[alternative d (a0 && (a1 || a2)) (a3+a4) (0) rfl]⟩
  | .remedyCA10877 a0 a1 =>
    let d : SourceReading.Decision Bool := LicenseFees.remedy_10877.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"10877",[[predicate d]]⟩
  | .errorCA10901 a0 a1 a2 a3 =>
    let d : SourceReading.Decision (Nat × Nat) := LicenseFees.error_10901.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"10901",[[computed d]]⟩
  | .agencyCA10951 a0 =>
    let d : SourceReading.Decision String := LicenseFees.agency_10951.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"10951",[[computed d]]⟩
  | .staffCA10952 a0 =>
    let d : SourceReading.Decision String := LicenseFees.staff_10952.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"10952",[[computed d]]⟩
  | .coachGeneralCA11003_1 a0 a1 =>
    let d : SourceReading.Decision Nat := LicenseFees.coachGeneral_11003_1.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"11003.1",[alternative d (a0) (a1) (0) rfl]⟩
  | .cityExclusionCA11005_2 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := LicenseFees.cityExclusion_11005_2.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"11005.2",[[predicate d]]⟩
  | .electionCA11005_5 a0 a1 =>
    let d : SourceReading.Decision Bool := LicenseFees.election_11005_5.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"11005.5",[[predicate d]]⟩
  | .personCA11204 a0 a1 =>
    let d : SourceReading.Decision Bool := Railcars.person_11204.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"11204",[[predicate d]]⟩
  | .classCA11206 a0 =>
    let d : SourceReading.Decision (Option String) := Railcars.class_11206.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"11206",[[optional d]]⟩
  | .inLieuCA11252 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := Railcars.inLieu_11252.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"11252",[[predicate d]]⟩
  | .reportTimeCA11272 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Date := Railcars.reportTime_11272.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"11272",[[computed d]]⟩
  | .valueCA11291 a0 a1 =>
    let d : SourceReading.Decision Nat := Railcars.value_11291.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"11291",[[computed d]]⟩
  | .estimateCA11311 a0 a1 a2 =>
    let d : SourceReading.Decision (Option (Nat × Nat)) := Railcars.estimate_11311.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"11311",[[optional d]]⟩
  | .serviceCA11312 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := Railcars.service_11312.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"11312",[[predicate d]]⟩
  | .redetermineCA11314 a0 a1 =>
    let d : SourceReading.Decision Bool := Railcars.redetermine_11314.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"11314",[[predicate d]]⟩

def recordedTransportRule := readPlan recordedTransportPlan
theorem recordedTransport_cases (k : String) (x : RecordedTransportQuestion) (v : Judgments Finding) :
    resolve (recordedTransportRule k) x = some v ↔ permits (recordedTransportRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
