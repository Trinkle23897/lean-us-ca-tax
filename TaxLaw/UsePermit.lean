import TaxLaw.FuelPermit
namespace TaxLaw.FuelSale
open SourceReading Procedure Merchants Lean
def useRevocation (fails properWrittenTimePlaceDemand heard : Bool) (noticeDays : Nat) :=
 fails && properWrittenTimePlaceDemand && heard && noticeDays≥10
def fourDays (begins entry : Date) :=
 begins.valid && entry.valid && begins.stamp≤entry.stamp && entry.stamp≤(California.Statute.plusDays 3 begins).stamp
def transferLiable (transferFailure transfereeUses knownOrImputed : Bool) :=
 transferFailure && transfereeUses && knownOrImputed
def finesFollow (liable relievedByBoard : Bool) (basis : Nat) :=
 liable && !relievedByBoard && [8779,8876,9352].contains basis
theorem transfer_exclusions (a b : Bool) :
 finesFollow a b 8780 = false ∧ finesFollow a b 9353 = false := by simp [finesFollow]
structure Collection where
 taxableSaleByVendor : Bool
 ordinaryTank : Bool
 unattended : Bool
 writtenAllBulkThisDevice : Bool
 authorizedTaxFreeWithThisVendor : Bool
def chargeAndReceiptAtSale (c : Collection) :=
 c.taxableSaleByVendor && !c.authorizedTaxFreeWithThisVendor &&
 (if c.unattended then !c.writtenAllBulkThisDevice else c.ordinaryTank)
structure Permission where
 validPermit : Bool
 designatedVendor : Bool
 consistentOutsideOrOffRoad : Bool
 transit8655 : Bool
 wouldConsistentlyOverpay : Bool
 adequateSecurity : Bool
def conditionsMet (x : Permission) :=
 (x.consistentOutsideOrOffRoad || x.transit8655) && x.wouldConsistentlyOverpay && x.adequateSecurity
def mayAuthorize (x : Permission) := x.validPermit && x.designatedVendor && conditionsMet x
theorem fails_even_if_transit (x : Permission) (h : x.adequateSecurity = false) :
 mayAuthorize x = false := by simp [mayAuthorize,conditionsMet,h]
def permit_8701 : Article "CA:8701" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (wouldUseHere,exempt8608,exemptTrip) := q
    wouldUseHere && !(exempt8608 || exemptTrip))⟩
def form_8702 : Article "CA:8702" :=
  ⟨CivicProperty.institution "Apply to the board using prescribed permit forms."⟩
def form_8712 : Article "CA:8712" :=
  ⟨form_8702.rule⟩
def userIssuance_8703 : Article "CA:8703" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (applied,requiredSecurityDeposited,canceled,revoked) := q
    (applied && requiredSecurityDeposited,!(canceled || revoked)))⟩
def revokeUser_8704 : Article "CA:8704" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Nat =>
    let (fails,notice,heard,n) := q
    useRevocation fails notice heard n)⟩
def unlawfulUser_8705 : Article "CA:8705" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (canceledOrRevoked,uses,compliant,newOrRestored) := q
    canceledOrRevoked && uses && !(compliant && newOrRestored))⟩
def impound_8706 : Article "CA:8706" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (revoked,continuedAfterProperNotice,complies,costsPaid) := q
    (revoked && continuedAfterProperNotice,!(complies && costsPaid)))⟩
def trip_8708 : Article "CA:8708" :=
  ⟨onFacts (fun q : Bool × Date × Date × Bool × Bool × Bool =>
    let (interstate,begins,entry,qualifiedRig,tankCarryOrVendorFillOnly,carriedOutPaid) := q
    let validTrip := interstate && fourDays begins entry
    (30,validTrip,validTrip && qualifiedRig && tankCarryOrVendorFillOnly,validTrip && qualifiedRig && carriedOutPaid))⟩
def permit_8711 : Article "CA:8711" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (wouldAct,accommodationAuthorized) := q
    wouldAct && !accommodationAuthorized)⟩
def vendorIssuance_8713 : Article "CA:8713" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (application,canceled,suspended,revoked) := q
    (application,!(canceled || suspended || revoked)))⟩
def vendorRevocation_8714 : Article "CA:8714" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Nat × Bool × Nat × Bool =>
    let (fails,properNotice,heard,days,agencySatisfied,fee,statutoryRefund) := q
    (useRevocation fails properNotice heard days,agencySatisfied && fee≥50,statutoryRefund))⟩
def vendorActs_8715 : Article "CA:8715" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (acts,licensed,suspended,revoked) := q
    acts && (!licensed || suspended || revoked))⟩
def transfer_8716 : Article "CA:8716" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool × Nat =>
    let (inactive,transferFailure,uses,known,relief,basis) := q
    let liable := transferLiable transferFailure uses known
    (inactive,liable,finesFollow liable relief basis))⟩
def accommodation_8732_1 : Article "CA:8732.1" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (bothSubdivisionsBothPermits,supplierReportsPays,bothKeepRecordsAndReport) := q
    bothSubdivisionsBothPermits && supplierReportsPays && bothKeepRecordsAndReport)⟩
def collect_8732 : Article "CA:8732" :=
  ⟨onFacts (fun q : Collection × Permission =>
    let (c,p) := q
    (chargeAndReceiptAtSale c,mayAuthorize p,!conditionsMet p))⟩
def loss_8732_5 : Article "CA:8732.5" :=
  ⟨onFacts (fun q : Date × Bool × Bool × Nat × Nat × Nat =>
    let (day,worthless,chargedOff,paidTax,recoveredGallons,delinquentDays) := q
    let qualifies := day.valid && day.stamp>19580701 && worthless && chargedOff
    (qualifies,if qualifies then paidTax else 0,if qualifies then recoveredGallons else 0,delinquentDays≥90))⟩
def stateDebt_8733 : Article "CA:8733" :=
  ⟨onFacts (fun q : Collection × Nat =>
    let (c,tax) := q
    if chargeAndReceiptAtSale c then tax else 0)⟩
def receiptDuty_8734 : Article "CA:8734" :=
  ⟨onFacts (fun q : Bool × Date =>
    let (requested,day) := q
    if requested then some day else none)⟩
def vendorProcedure_8735 : Article "CA:8735" :=
  ⟨onFacts (fun q : Nat × Bool =>
    let (chapter,vendor) := q
    vendor && chapter≥4 && chapter≤9)⟩
end TaxLaw.FuelSale
