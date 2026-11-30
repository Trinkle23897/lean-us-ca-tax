import TaxLaw.SingleRuleBinding
import TaxLaw.MobileOffsets
import TaxLaw.OilAccounts
import TaxLaw.ServiceLines
import TaxLaw.TankMaintenance
import TaxLaw.TelephoneFunds

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive RecordedSurchargesFrom46027Question where
  | watersCA46027 («withinState» : Bool) («surface» : Bool) («ground» : Bool)
  | tankerCA46028 («powered» : Bool) («waterborne» : Bool) («constructedOrAdaptedBulkCommercialOil» : Bool)
  | vesselCA46029 («barge» : Bool) («tanker» : Bool)
  | debtCA46053 («operatorCollected» : Nat) («remitted» : Nat)
  | recordsCA46602 («payer» : Bool) («sufficientRequiredRecords» : Bool)
  | powerCA46603 («feepayer» : Bool) («necessaryExamination» : Bool)
  | treasurerCA46651 («under46051» : Nat) («under46052» : Nat)
  | drawCA46652 («controllerOrder» : Bool) («authorizedRefund» : Nat)
  | recordsSanctionCA46702 («knowinglyFalseRefusesInspectionMissingBusinessRecordsOrAltersToFalsify» : Bool)
  | generalCA46704 («conviction» : Bool) («specificPunishment» : Bool)
  | felonyCA46705 («felonyConviction» : Bool) («specificPunishment» : Bool)
  | previousCA50105 («earlierProceedingOrRight» : Bool) («conformingProceduresPossible» : Bool)
  | auditCA50153 («payerOrCoveredOperator» : Bool) («necessaryExamination» : Bool)
  | drawCA50158 («controllerOrder» : Bool) («authorizedRefund» : Nat)
  | successorCA50160 («successorOrOtherListed» : Bool) («directlyInterested» : Bool) («permittedFeeData» : Bool)
  | unchangedCA50161 («exception50159BCor50162» : Bool)
  | publicAgencyCA41006 («californiaState» : Bool) («localEnumeratedHere» : Bool) («authorizedOrProvidesEmergency» : Bool)
  | purchaseCA41007_4 («titlePossessionExchangeBarter» : Bool) («consideration» : Bool)
  | monthCA41008 («day» : Date)
  | stateLineCA41010 («line233» : Bool) («caBillingAddress» : Bool)
  | publicPhoneCA41012 («companyFurnished» : Bool) («coin» : Bool) («publicAccess» : Bool)
  | constitutionalCA41027 («levyProhibited» : Bool) («liability» : Nat)
  | notifyCA41032 («registeredSellerOrServiceSupplier» : Bool) («notifiedByOES» : Bool)
  | jointCA41045 («practicable» : Bool) («prepaid41028» : Bool)
  | pendingCA41049 («validRulingRequestReceived» : Option Date) («ruled» : Bool)
  | retainCA41129 («supplierOrSellerInState» : Bool) («formAsRequired» : Bool)
  | auditCA41130 («authorized» : Bool) («properNotification» : Bool) («reasonableTime» : Bool)
  | accessCA41131 («cpucOrDesignatedRegulatorOperatorOwner» : Bool) («recordsPertain» : Bool)
  | trustCA41136_1 («fund» : Nat) («appropriated41136» : Nat)
  | reimburseCA41137_1 («appropriated» : Bool) («localIncrementalOrReimbursement» : Bool) («billed» : Nat) («alreadyCovered» : Nat) («approvedOrTariffCeiling» : Nat)
  | firstFiscalCA41139 («funded» : Bool) («approved» : Bool) («submitted» : Date)
  | reimburseCA41141 («appropriated» : Bool) («localClaimEligible» : Bool) («billed» : Nat) («alreadyCovered» : Nat) («approvedOrTariffCeiling» : Nat)
  | noAppropriationCA41142 («specifiedAppropriationFailure» : Bool) («sinceAdequatelyRestored» : Bool)
  | registerCA42103_2 («seller» : Bool) («exempt42101_7» : Bool)
  | annualCA42109 («totalCost» : Nat) («recovered» : Nat)
  | sunsetCA42111 («date» : Date) («effectiveLaterStatutoryExtension» : Bool)
  deriving Repr, ToJson, FromJson

def recordedSurchargesFrom46027Plan : RecordedSurchargesFrom46027Question → Plan Finding
  | .watersCA46027 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := ResourceFee.waters_46027.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"46027",[[qualified d (a0 && a1) a2 rfl]]⟩
  | .tankerCA46028 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := ResourceFee.tanker_46028.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"46028",[[predicate d]]⟩
  | .vesselCA46029 a0 a1 =>
    let d : SourceReading.Decision Bool := ResourceFee.vessel_46029.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"46029",[[predicate d]]⟩
  | .debtCA46053 a0 a1 =>
    let d : SourceReading.Decision Nat := ResourceFee.debt_46053.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"46053",[[computed d]]⟩
  | .recordsCA46602 a0 a1 =>
    let d : SourceReading.Decision Bool := ResourceFee.records_46602.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"46602",[[qualified d (a0) a1 rfl]]⟩
  | .powerCA46603 a0 a1 =>
    let d : SourceReading.Decision Bool := ResourceFee.power_46603.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"46603",[[predicate d]]⟩
  | .treasurerCA46651 a0 a1 =>
    let d : SourceReading.Decision ((String × Nat) × String × Nat) := ResourceFee.treasurer_46651.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"46651",[[computed d]]⟩
  | .drawCA46652 a0 a1 =>
    let d : SourceReading.Decision Nat := ResourceFee.draw_46652.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"46652",[alternative d (a0) (a1) (0) rfl]⟩
  | .recordsSanctionCA46702 a0 =>
    let d : SourceReading.Decision (Option (Nat × Nat × Nat × Nat × Bool)) := ResourceFee.recordsSanction_46702.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"46702",[[optional d]]⟩
  | .generalCA46704 a0 a1 =>
    let d : SourceReading.Decision (Option (Nat × Nat × Bool)) := ResourceFee.general_46704.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"46704",[[optional d]]⟩
  | .felonyCA46705 a0 a1 =>
    let d : SourceReading.Decision (Option (Nat × Nat × Bool)) := ResourceFee.felony_46705.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"46705",[[optional d]]⟩
  | .previousCA50105 a0 a1 =>
    let d : SourceReading.Decision (Bool × Bool) := ResourceFee.previous_50105.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"50105",[[computed d]]⟩
  | .auditCA50153 a0 a1 =>
    let d : SourceReading.Decision Bool := ResourceFee.audit_50153.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"50153",[[predicate d]]⟩
  | .drawCA50158 a0 a1 =>
    let d : SourceReading.Decision Nat := ResourceFee.draw_50158.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"50158",[alternative d (a0) (a1) (0) rfl]⟩
  | .successorCA50160 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := ResourceFee.successor_50160.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"50160",[[predicate d]]⟩
  | .unchangedCA50161 a0 =>
    let d : SourceReading.Decision Bool := ResourceFee.unchanged_50161.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"50161",[[predicate d]]⟩
  | .publicAgencyCA41006 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := Telephone.publicAgency_41006.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"41006",[[predicate d]]⟩
  | .purchaseCA41007_4 a0 a1 =>
    let d : SourceReading.Decision Bool := Telephone.purchase_41007_4.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"41007.4",[[predicate d]]⟩
  | .monthCA41008 a0 =>
    let d : SourceReading.Decision (Nat × Nat) := Telephone.month_41008.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"41008",[[computed d]]⟩
  | .stateLineCA41010 a0 a1 =>
    let d : SourceReading.Decision Bool := Telephone.stateLine_41010.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"41010",[[predicate d]]⟩
  | .publicPhoneCA41012 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := Telephone.publicPhone_41012.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"41012",[[predicate d]]⟩
  | .constitutionalCA41027 a0 a1 =>
    let d : SourceReading.Decision Nat := Telephone.constitutional_41027.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"41027",[alternative d (a0) (0) (a1) rfl]⟩
  | .notifyCA41032 a0 a1 =>
    let d : SourceReading.Decision Bool := Telephone.notify_41032.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"41032",[[predicate d]]⟩
  | .jointCA41045 a0 a1 =>
    let d : SourceReading.Decision Bool := Telephone.joint_41045.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"41045",[[qualified d (a0) a1 rfl]]⟩
  | .pendingCA41049 a0 a1 =>
    let d : SourceReading.Decision (Option Date × Bool) := Telephone.pending_41049.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"41049",[[computed d]]⟩
  | .retainCA41129 a0 a1 =>
    let d : SourceReading.Decision Bool := Telephone.retain_41129.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"41129",[[qualified d (a0) a1 rfl]]⟩
  | .auditCA41130 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := Telephone.audit_41130.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"41130",[[predicate d]]⟩
  | .accessCA41131 a0 a1 =>
    let d : SourceReading.Decision Bool := Telephone.access_41131.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"41131",[[predicate d]]⟩
  | .trustCA41136_1 a0 a1 =>
    let d : SourceReading.Decision Nat := Telephone.trust_41136_1.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"41136.1",[[computed d]]⟩
  | .reimburseCA41137_1 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision Nat := Telephone.reimburse_41137_1.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"41137.1",[[computed d]]⟩
  | .firstFiscalCA41139 a0 a1 a2 =>
    let d : SourceReading.Decision (Option Nat) := Telephone.firstFiscal_41139.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"41139",[[optional d]]⟩
  | .reimburseCA41141 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision Nat := Telephone.reimburse_41141.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"41141",[[computed d]]⟩
  | .noAppropriationCA41142 a0 a1 =>
    let d : SourceReading.Decision Bool := Telephone.noAppropriation_41142.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"41142",[[qualified d (a0) a1 rfl]]⟩
  | .registerCA42103_2 a0 a1 =>
    let d : SourceReading.Decision Bool := Telephone.register_42103_2.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"42103.2",[[qualified d (a0) a1 rfl]]⟩
  | .annualCA42109 a0 a1 =>
    let d : SourceReading.Decision (Nat × Nat) := Telephone.annual_42109.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"42109",[[computed d]]⟩
  | .sunsetCA42111 a0 a1 =>
    let d : SourceReading.Decision Bool := Telephone.sunset_42111.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"42111",[[predicate d]]⟩

def recordedSurchargesFrom46027Rule := readPlan recordedSurchargesFrom46027Plan
theorem recordedSurchargesFrom46027_cases (k : String) (x : RecordedSurchargesFrom46027Question) (v : Judgments Finding) :
    resolve (recordedSurchargesFrom46027Rule k) x = some v ↔ permits (recordedSurchargesFrom46027Rule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
