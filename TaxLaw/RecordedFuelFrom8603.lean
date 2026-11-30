import TaxLaw.SingleRuleBinding
import TaxLaw.FuelEnforcement
import TaxLaw.FuelPermit
import TaxLaw.FuelRecords
import TaxLaw.InterstateFuels
import TaxLaw.TransportAccounts
import TaxLaw.UseFuels
import TaxLaw.UsePermit

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive RecordedFuelFrom8603Question where
  | vehiclesCA8603 («selfPropelled» : Bool) («highwayOperationOrSuitability» : Bool) («fixedRailOnly» : Bool)
  | personCA8606 («naturalOrListedEntity» : Bool) («stateOrPoliticalSubdivision» : Bool) («groupActingAsUnit» : Bool)
  | usesCA8607 («caFill» : Bool) («permittedOther» : Bool) («provenOtherwise» : Bool) («consumed» : Bool)
  | saleCA8611 («title» : Bool) («possession» : Bool) («exchangeBarter» : Bool) («consideration» : Bool)
  | tankCA8612 («suppliesPropulsion» : Bool) («cargo» : Bool)
  | naturalCA8613 («naturalHydrocarbonGasOrVaporMixture» : Bool) («principallyMethane» : Bool)
  | standardCA8615 («psiHundredths» : Nat) («fahrenheit» : Int)
  | interstateCA8619 («caPropulsion» : Bool) («crossBorder» : Bool)
  | forestCA8653_1 («usdaJurisdiction» : Bool) («contributesConstructionOrMaintenance» : Bool) («byAgreementOrPermission» : Bool)
  | offRoadCA8653 («established» : Bool) («offHighwayVehicle» : Bool)
  | interstateRuleCA8691 («interstateUser» : Bool) («day» : Date)
  | permitCA8701 («wouldUseHere» : Bool) («exempt8608» : Bool) («exemptTrip» : Bool)
  | userIssuanceCA8703 («applied» : Bool) («requiredSecurityDeposited» : Bool) («canceled» : Bool) («revoked» : Bool)
  | revokeUserCA8704 («fails» : Bool) («notice» : Bool) («heard» : Bool) («n» : Nat)
  | unlawfulUserCA8705 («canceledOrRevoked» : Bool) («uses» : Bool) («compliant» : Bool) («newOrRestored» : Bool)
  | impoundCA8706 («revoked» : Bool) («continuedAfterProperNotice» : Bool) («complies» : Bool) («costsPaid» : Bool)
  | restorePermitCA8707 («revoked» : Bool) («arrearsPaid» : Bool) («compliant» : Bool) («feePaid» : Nat) («refundException» : Bool)
  | permitCA8711 («wouldAct» : Bool) («accommodationAuthorized» : Bool)
  | vendorIssuanceCA8713 («application» : Bool) («canceled» : Bool) («suspended» : Bool) («revoked» : Bool)
  | vendorRevocationCA8714 («fails» : Bool) («properNotice» : Bool) («heard» : Bool) («days» : Nat) («agencySatisfied» : Bool) («fee» : Nat) («statutoryRefund» : Bool)
  | vendorActsCA8715 («acts» : Bool) («licensed» : Bool) («suspended» : Bool) («revoked» : Bool)
  | receiptDutyCA8734 («requested» : Bool) («day» : Date)
  | vendorProcedureCA8735 («chapter» : Nat) («vendor» : Bool)
  | receiptsCA9253 («listedPerson» : Bool) («failureToKeep» : Bool)
  | booksCA9254 («officialOrAuthorizedAgent» : Bool) («coveredPerson» : Bool) («forCompliance» : Bool)
  | dmvInquiryCA9256 («beforeRegistration» : Bool) («taxablePropulsion» : Bool)
  | transferWithScheduleCA9301 («received» : Nat) («specifiedReinstatementOverpayment» : Nat)
  | refundFirstCA9303 («deposits» : Nat) («refunds» : Nat)
  | useOffenseCA9351 («placedOrAcquiredOutsideAndUsed» : Bool) («vendorCollects» : Bool) («actualUser» : Bool) («licensed» : Bool) («exempt» : Bool)
  | reportsCA9352 («failuresOrRefusals» : Nat)
  | falseReturnCA9353 («duty» : Bool) («falseOrFraud» : Bool) («intent» : Bool)
  | residualCA9354 («violation» : Bool) («otherwiseProvided» : Bool)
  | supersedeCA9405 («conflict» : Bool) («constitutionBars» : Bool)
  | contractorCA9410 («directlyEngaged» : Bool) («subcontractor» : Bool)
  | agreementCA9411 («amendedArticles» : Bool) («proceduresManual» : Bool) («auditManual» : Bool)
  | refundLaterCA9425 («exemption8651» : Bool) («iftaReturn» : Bool)
  deriving Repr, ToJson, FromJson

def recordedFuelFrom8603Plan : RecordedFuelFrom8603Question → Plan Finding
  | .vehiclesCA8603 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := FuelSale.vehicles_8603.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"8603",[[qualified d (a0 && a1) a2 rfl]]⟩
  | .personCA8606 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := FuelSale.person_8606.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"8606",[[predicate d]]⟩
  | .usesCA8607 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := FuelSale.uses_8607.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"8607",[[predicate d]]⟩
  | .saleCA8611 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := FuelSale.sale_8611.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"8611",[[predicate d]]⟩
  | .tankCA8612 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.tank_8612.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"8612",[[qualified d (a0) a1 rfl]]⟩
  | .naturalCA8613 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.natural_8613.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"8613",[[predicate d]]⟩
  | .standardCA8615 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.standard_8615.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"8615",[[predicate d]]⟩
  | .interstateCA8619 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.interstate_8619.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"8619",[[predicate d]]⟩
  | .forestCA8653_1 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := FuelSale.forest_8653_1.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"8653.1",[[predicate d]]⟩
  | .offRoadCA8653 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.offRoad_8653.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"8653",[[predicate d]]⟩
  | .interstateRuleCA8691 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.interstateRule_8691.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"8691",[[predicate d]]⟩
  | .permitCA8701 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := FuelSale.permit_8701.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"8701",[[predicate d]]⟩
  | .userIssuanceCA8703 a0 a1 a2 a3 =>
    let d : SourceReading.Decision (Bool × Bool) := FuelSale.userIssuance_8703.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"8703",[[computed d]]⟩
  | .revokeUserCA8704 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := FuelSale.revokeUser_8704.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"8704",[[predicate d]]⟩
  | .unlawfulUserCA8705 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := FuelSale.unlawfulUser_8705.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"8705",[[predicate d]]⟩
  | .impoundCA8706 a0 a1 a2 a3 =>
    let d : SourceReading.Decision (Bool × Bool) := FuelSale.impound_8706.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"8706",[[computed d]]⟩
  | .restorePermitCA8707 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision (Bool × Bool) := FuelSale.restorePermit_8707.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"8707",[[computed d]]⟩
  | .permitCA8711 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.permit_8711.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"8711",[[qualified d (a0) a1 rfl]]⟩
  | .vendorIssuanceCA8713 a0 a1 a2 a3 =>
    let d : SourceReading.Decision (Bool × Bool) := FuelSale.vendorIssuance_8713.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"8713",[[computed d]]⟩
  | .vendorRevocationCA8714 a0 a1 a2 a3 a4 a5 a6 =>
    let d : SourceReading.Decision (Bool × Bool × Bool) := FuelSale.vendorRevocation_8714.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4,a5,a6))
    ⟨"8714",[[computed d]]⟩
  | .vendorActsCA8715 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := FuelSale.vendorActs_8715.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"8715",[[predicate d]]⟩
  | .receiptDutyCA8734 a0 a1 =>
    let d : SourceReading.Decision (Option Date) := FuelSale.receiptDuty_8734.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"8734",[[optional d]]⟩
  | .vendorProcedureCA8735 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.vendorProcedure_8735.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"8735",[[predicate d]]⟩
  | .receiptsCA9253 a0 a1 =>
    let d : SourceReading.Decision (Bool × Bool) := FuelSale.receipts_9253.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"9253",[[computed d]]⟩
  | .booksCA9254 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := FuelSale.books_9254.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"9254",[[predicate d]]⟩
  | .dmvInquiryCA9256 a0 a1 =>
    let d : SourceReading.Decision (Bool × Bool) := FuelSale.dmvInquiry_9256.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"9256",[[computed d]]⟩
  | .transferWithScheduleCA9301 a0 a1 =>
    let d : SourceReading.Decision Nat := FuelSale.transferWithSchedule_9301.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"9301",[[computed d]]⟩
  | .refundFirstCA9303 a0 a1 =>
    let d : SourceReading.Decision (Nat × Nat) := FuelSale.refundFirst_9303.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"9303",[[computed d]]⟩
  | .useOffenseCA9351 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision (Option (Nat × Nat × Nat)) := FuelSale.useOffense_9351.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"9351",[[optional d]]⟩
  | .reportsCA9352 a0 =>
    let d : SourceReading.Decision Nat := FuelSale.reports_9352.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"9352",[[computed d]]⟩
  | .falseReturnCA9353 a0 a1 a2 =>
    let d : SourceReading.Decision (Option (Nat × Nat × Nat)) := FuelSale.falseReturn_9353.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"9353",[[optional d]]⟩
  | .residualCA9354 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.residual_9354.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"9354",[[qualified d (a0) a1 rfl]]⟩
  | .supersedeCA9405 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.supersede_9405.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"9405",[[predicate d]]⟩
  | .contractorCA9410 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.contractor_9410.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"9410",[[predicate d]]⟩
  | .agreementCA9411 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := FuelSale.agreement_9411.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"9411",[[predicate d]]⟩
  | .refundLaterCA9425 a0 a1 =>
    let d : SourceReading.Decision (Bool × Bool) := FuelSale.refundLater_9425.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"9425",[[computed d]]⟩

def recordedFuelFrom8603Rule := readPlan recordedFuelFrom8603Plan
theorem recordedFuelFrom8603_cases (k : String) (x : RecordedFuelFrom8603Question) (v : Judgments Finding) :
    resolve (recordedFuelFrom8603Rule k) x = some v ↔ permits (recordedFuelFrom8603Rule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
