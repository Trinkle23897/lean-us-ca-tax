import TaxLaw.SingleRuleBinding
import TaxLaw.CollegeAssets
import TaxLaw.CountyLiens
import TaxLaw.DeferredHousehold
import TaxLaw.DutyProperty
import TaxLaw.ExemptionEvidence
import TaxLaw.HouseClaimTime
import TaxLaw.MuseumAndVessel
import TaxLaw.NonprofitUse
import TaxLaw.ProtectedUses
import TaxLaw.VeteranTimeliness

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive RecordedPropertyReliefQuestion where
  | otherOathCA253 («establishedQualifyingCause» : Bool) («unableToAttend» : Bool) («deputyUnavailable» : Bool)
  | translationCA255_8 («spanishOriginLatestCensus» : Nat) («population» : Nat)
  | waivedCA260 («requiredProcedureFailed» : Bool) («applicableOverridingRelief» : Bool)
  | overseasCA273 («periodAndFailureDueToOverseasService» : Bool)
  | sendReminderCA278 («priorClaimant» : Bool) («transferredSincePriorLien» : Bool)
  | presumptionCA201 («here» : Bool) («federalExempt» : Bool) («stateExempt» : Bool)
  | parksCA201_7 («qualifyingNonprofitAgreement» : Bool) («stateOwned» : Bool) («parkUse» : Bool)
  | pupilsCA202_6 («authorizedStudentOrg» : Bool) («personalOnlyStatutoryActivities» : Bool)
  | ucPersonalCA202_7 («personalOwnedOrUsed» : Bool) («ucStudentGovernment» : Bool) («ucAffiliatedNonprofitBookstore» : Bool)
  | attributionCA203_1 («personalOwnedOrUsed» : Bool) («affiliatedNonprofitBookstore» : Bool)
  | cemeteryScopeCA204 («heldOrUsedOnlyBurialCare» : Bool) («forProfit» : Bool)
  | churchScopeCA206 («buildingLandOrEquipment» : Bool) («exclusiveWorshipOrSection5» : Bool)
  | worshipLeaseTwelfthsCA206_2 («reflected» : Bool) («paid» : Bool) («reduction» : Nat) («wholeOrPartialMonths» : Nat)
  | vesselCA209 («burdenTons» : Nat) («passengerOrFreightPrimary» : Bool) («forState» : Bool)
  | duringConstructionCA209_5 («burden» : Nat) («displacement» : Nat) («hereUnderConstruction» : Bool) («interestOrSpecificPartsHeldThereByBuilder» : Bool) («forState» : Bool)
  | veteransCA215 («personal» : Bool) («chartered» : Bool) («exclusive» : Bool) («nonprofit» : Bool) («noInurement» : Bool)
  | protectedBingoCA215_2 («qualifiedOwner» : Bool) («primaryUse» : Bool) («bingo326point5» : Bool) («exclusivelyCharitableProceeds» : Bool)
  | programmingCA215_5 («nonprofitEducationalTvCorpNoPaidAds» : Bool) («nonprofitNoncommercialAmOrFmEduOrg» : Bool) («onlyProgramProduction» : Bool) («personalOwnedOrLeasedExclusiveUse» : Bool) («noInurement» : Bool)
  | blindStandCA216 («licensedQualifyingBlindOperator» : Bool) («inventoryValue» : Nat)
  | serviceOnlyCA220 («hereOnLienSolelyForMaintenanceOrModification» : Bool) («normallyBasedHere» : Bool) («operatedWithinOrIntoCA» : Bool)
  | zooCA222 («qualifying214ZoologicalSocietyOwner» : Bool) («exclusiveZooOrDisplayOnPublicLand» : Bool) («personal» : Bool)
  | groundsCA222_5 («qualifying214ZooSociety» : Bool) («possessoryInterestPublicLand» : Bool) («exclusiveZooOrDisplay» : Bool)
  | seedCA234 («growerSeedPotatoes» : Bool) («heldLienForFieldPlanting» : Bool) («plantedByGrowerInYear» : Bool) («nursery» : Bool)
  | contextCA20801 («contextRequiresOtherwise» : Bool)
  | propertyTaxesCA20807 («imposedOnResidenceRequestedYear» : Bool) («adValorem» : Nat) («specialAssessment» : Nat)
  | resolutionCA20810 («resolution» : Bool) («retro» : Bool) («due» : Date)
  | feeCA20820 («county» : Bool) («submission» : Bool) («complies54985» : Bool) («reservedForAdmin» : Bool) («amount» : Nat)
  | fundCA20822 («participates» : Bool) («subvention» : Bool) («administration» : Bool)
  | lateChargesCA20824 («timely» : Bool) («willfulFailure» : Bool) («charges» : Nat) («accompanying» : Nat)
  | returnExcessCA20825 («paid» : Nat) («lienDue» : Nat)
  | sitesCA214_1 («date» : Date) («facilitiesInConstructionDedicatedForExemptUseOrNecessaryLand» : Bool)
  | hospitalNeedsCA214_11 («nonprofitOwnsOperates» : Bool) («otherwiseQualified» : Bool) («exclusivelyServesExemptHospitalNeeds» : Bool)
  | redevelopFourthsCA214_13 («completion» : Date) («transferredToRequiredOwner» : Option Date) («now» : Date) («unassessedTaxes» : Nat)
  | belowCollegeCA214_4 («attendanceExempts48222» : Bool) («enrolled» : Nat) («excused48221or48226» : Nat)
  | physiciansCA214_7 («hospitalPhysicianUseOrFees» : Bool) («leasedGeneralPracticeOffice» : Bool)
  deriving Repr, ToJson, FromJson

def recordedPropertyReliefPlan : RecordedPropertyReliefQuestion → Plan Finding
  | .otherOathCA253 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := ParcelClaims.otherOath.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"253",[[predicate d]]⟩
  | .translationCA255_8 a0 a1 =>
    let d : SourceReading.Decision Bool := ParcelClaims.translation.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"255.8",[[predicate d]]⟩
  | .waivedCA260 a0 a1 =>
    let d : SourceReading.Decision Bool := ParcelClaims.waived.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"260",[[qualified d (a0) a1 rfl]]⟩
  | .overseasCA273 a0 =>
    let d : SourceReading.Decision String := ParcelClaims.overseas.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"273",[[computed d]]⟩
  | .sendReminderCA278 a0 a1 =>
    let d : SourceReading.Decision Bool := ParcelClaims.sendReminder.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"278",[[qualified d (a0) a1 rfl]]⟩
  | .presumptionCA201 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := CivicProperty.presumption.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"201",[[qualified d (a0 && !a1) a2 rfl]]⟩
  | .parksCA201_7 a0 a1 a2 =>
    let d : SourceReading.Decision (Bool × Bool) := CivicProperty.parks.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"201.7",[[computed d]]⟩
  | .pupilsCA202_6 a0 a1 =>
    let d : SourceReading.Decision Bool := CivicProperty.pupils.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"202.6",[[predicate d]]⟩
  | .ucPersonalCA202_7 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := CivicProperty.ucPersonal.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"202.7",[[predicate d]]⟩
  | .attributionCA203_1 a0 a1 =>
    let d : SourceReading.Decision Bool := CivicProperty.attribution.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"203.1",[[predicate d]]⟩
  | .cemeteryScopeCA204 a0 a1 =>
    let d : SourceReading.Decision Bool := CivicProperty.cemeteryScope.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"204",[[qualified d (a0) a1 rfl]]⟩
  | .churchScopeCA206 a0 a1 =>
    let d : SourceReading.Decision Bool := CivicProperty.churchScope.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"206",[[predicate d]]⟩
  | .worshipLeaseTwelfthsCA206_2 a0 a1 a2 a3 =>
    let d : SourceReading.Decision (Nat × Nat) := CivicProperty.worshipLeaseTwelfths.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"206.2",[[computed d]]⟩
  | .vesselCA209 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := CivicProperty.vessel.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"209",[[qualified d (a0>50 && a1) a2 rfl]]⟩
  | .duringConstructionCA209_5 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision Bool := CivicProperty.duringConstruction.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"209.5",[[predicate d]]⟩
  | .veteransCA215 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision Bool := CivicProperty.veterans.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"215",[[predicate d]]⟩
  | .protectedBingoCA215_2 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := CivicProperty.protectedBingo.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"215.2",[[predicate d]]⟩
  | .programmingCA215_5 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision Bool := CivicProperty.programming.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"215.5",[[predicate d]]⟩
  | .blindStandCA216 a0 a1 =>
    let d : SourceReading.Decision Nat := CivicProperty.blindStand.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"216",[[computed d]]⟩
  | .serviceOnlyCA220 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := CivicProperty.serviceOnly.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"220",[[qualified d (a0 && !a1) a2 rfl]]⟩
  | .zooCA222 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := CivicProperty.zoo.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"222",[[predicate d]]⟩
  | .groundsCA222_5 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := CivicProperty.grounds.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"222.5",[[predicate d]]⟩
  | .seedCA234 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := CivicProperty.seed.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"234",[[qualified d (a0 && a1 && a2) a3 rfl]]⟩
  | .contextCA20801 a0 =>
    let d : SourceReading.Decision Bool := CountyDeferral.context_20801.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"20801",[[predicate d]]⟩
  | .propertyTaxesCA20807 a0 a1 a2 =>
    let d : SourceReading.Decision Nat := CountyDeferral.propertyTaxes_20807.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"20807",[alternative d (a0) (a1+a2) (0) rfl]⟩
  | .resolutionCA20810 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := CountyDeferral.resolution_20810.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"20810",[[predicate d]]⟩
  | .feeCA20820 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision Nat := CountyDeferral.fee_20820.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"20820",[alternative d (a0 && a1 && a2 && a3) (a4) (0) rfl]⟩
  | .fundCA20822 a0 a1 a2 =>
    let d : SourceReading.Decision (Bool × Bool) := CountyDeferral.fund_20822.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"20822",[[computed d]]⟩
  | .lateChargesCA20824 a0 a1 a2 a3 =>
    let d : SourceReading.Decision (Nat × Bool) := CountyDeferral.lateCharges_20824.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"20824",[[computed d]]⟩
  | .returnExcessCA20825 a0 a1 =>
    let d : SourceReading.Decision Nat := CountyDeferral.returnExcess_20825.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"20825",[[computed d]]⟩
  | .sitesCA214_1 a0 a1 =>
    let d : SourceReading.Decision Bool := WelfareLand.sites.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"214.1",[[predicate d]]⟩
  | .hospitalNeedsCA214_11 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := WelfareLand.hospitalNeeds.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"214.11",[[predicate d]]⟩
  | .redevelopFourthsCA214_13 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Nat := WelfareLand.redevelopFourths.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"214.13",[[computed d]]⟩
  | .belowCollegeCA214_4 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := WelfareLand.belowCollege.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"214.4",[[predicate d]]⟩
  | .physiciansCA214_7 a0 a1 =>
    let d : SourceReading.Decision Bool := WelfareLand.physicians.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"214.7",[[qualified d (a0) a1 rfl]]⟩

def recordedPropertyReliefRule := readPlan recordedPropertyReliefPlan
theorem recordedPropertyRelief_cases (k : String) (x : RecordedPropertyReliefQuestion) (v : Judgments Finding) :
    resolve (recordedPropertyReliefRule k) x = some v ↔ permits (recordedPropertyReliefRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
