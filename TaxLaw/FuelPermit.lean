import TaxLaw.UnitOrFlat
import TaxLaw.SecurityRelease
namespace TaxLaw.FuelSale
open SourceReading Procedure Merchants Lean
def restore (revoked arrearsPaid compliant : Bool) (feePaid : Nat) :=
 revoked && arrearsPaid && compliant && feePaid ≥ 50
theorem no_free_restoration (a b c : Bool) (n : Nat) (h : n<50) :
 restore a b c n = false := by simp [restore,Nat.not_le_of_gt h]
structure Refusal where
 formerlyRevokedForCause : Bool
 foundBadFaith : Bool
 foundNotRealParty : Bool
 hearingGranted : Bool
 writtenTimePlaceSentAsRequired : Bool
 noticeDays : Nat
def refusalGround (x : Refusal) :=
 x.formerlyRevokedForCause || x.foundBadFaith || x.foundNotRealParty
def mayRefuse (x : Refusal) :=
 refusalGround x && x.hearingGranted && x.writtenTimePlaceSentAsRequired && x.noticeDays ≥ 10
theorem refusal_requires_process (x : Refusal) (h : mayRefuse x) :
 refusalGround x ∧ x.hearingGranted ∧ x.writtenTimePlaceSentAsRequired ∧ 10≤x.noticeDays := by
 simpa [mayRefuse,and_assoc] using h
inductive Licensee where
 | supplier | ultimate | government | exemptBus | highway | interstate | other
 deriving DecidableEq
def inactiveRevoke (diesel : Bool) (kind : Licensee) (active : Bool) :=
 !active && (kind == Licensee.supplier || diesel && kind != Licensee.other)
def licensedCarriage (pipelineOrVessel operatingTrainTransportsOtherCovered
 hasLicense hasAlternativeTrainPermit : Bool) :=
 (pipelineOrVessel && !hasLicense) ||
 (operatingTrainTransportsOtherCovered && !(hasLicense || hasAlternativeTrainPermit))
def supplierPermit_7451 : Article "CA:7451" :=
  ⟨onFacts (fun q : Roles × Bool × Bool =>
    let (x,acts,hasPriorLicense) := q
    (supplies x,acts && !hasPriorLicense))⟩
def supplierPermit_60131 : Article "CA:60131" :=
  ⟨supplierPermit_7451.rule⟩
def form_7452 : Article "CA:7452" :=
  ⟨CivicProperty.institution "Apply on forms prescribed, prepared and furnished by the agency."⟩
def form_60142 : Article "CA:60142" :=
  ⟨form_7452.rule⟩
def nontransferable_7453 : Article "CA:7453" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
    let (securityRequired,deposited,issuedToSamePerson,canceled,revoked) := q
    (!securityRequired || deposited,issuedToSamePerson && !canceled && !revoked))⟩
def nontransferable_60133 : Article "CA:60133" :=
  ⟨nontransferable_7453.rule⟩
def nontransferable_60143 : Article "CA:60143" :=
  ⟨nontransferable_7453.rule⟩
def nontransferable_60163 : Article "CA:60163" :=
  ⟨nontransferable_7453.rule⟩
def industry_7460 : Article "CA:7460" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (receivesBulkBlendstock,ownUseNonFinishedProduction,operates,previouslyLicensed) := q
    (receivesBulkBlendstock && ownUseNonFinishedProduction,operates && !previouslyLicensed))⟩
def carrier_7470 : Article "CA:7470" :=
  ⟨onFacts (fun q : Bool × Bool × Date × Bool × Bool =>
    let (pipelineOrVessel,trainTransportsCovered,day,licensed,alternativeTrainPermit) := q
    licensedCarriage pipelineOrVessel (trainTransportsCovered && day.stamp≥20090101) licensed alternativeTrainPermit)⟩
def carrier_60135 : Article "CA:60135" :=
  ⟨carrier_7470.rule⟩
def bondCeiling_7486 : Article "CA:7486" :=
  ⟨ExciseSecurity.dieselLimit_60401.rule⟩
def paymentDay_7487 : Article "CA:7487" :=
  ⟨onFacts (fun q : Bool × Bool × Date =>
    let (applied,cashOrInsuredDepositOnCessation,ceased) := q
    if applied && cashOrInsuredDepositOnCessation then some ceased else none)⟩
def busPermit_60141 : Article "CA:60141" :=
  ⟨onFacts (fun q : Bool × Bool × BusUse × Bool × Bool =>
    let (ownerOperatorOrController,charter,uses,operating,licensed) := q
    (ownerOperatorOrController && exemptBus charter uses,operating && !licensed))⟩
def governmentPermit_60146 : Article "CA:60146" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
    let (gov,paid,roadOnly,operatesHere,licensed) := q
    govNeedsLicenseAndReturn gov paid roadOnly && operatesHere && !licensed)⟩
def ultimatePermit_60151 : Article "CA:60151" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (actsAsVendor,licensedVendor,supplierLicenseCovers) := q
    actsAsVendor && !(licensedVendor || supplierLicenseCovers))⟩
def history_60153 : Article "CA:60153" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
    let (meetsRequirements,filing,deposit,payment,claims) := q
    meetsRequirements && filing && deposit && payment && claims)⟩
def qualifiedPermit_60161 : Article "CA:60161" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (prospective,irsQualified,busGovOrInterstateLicense) := q
    (prospective && !busGovOrInterstateLicense,irsQualified))⟩
def discretion_7491 : Article "CA:7491" :=
  ⟨onFacts mayRefuse⟩
def discretion_60171 : Article "CA:60171" :=
  ⟨onFacts mayRefuse⟩
def beforeRefusal_7492 : Article "CA:7492" :=
  ⟨onFacts (fun x : Refusal => x.hearingGranted && x.writtenTimePlaceSentAsRequired && x.noticeDays ≥ 10)⟩
def beforeRefusal_60172 : Article "CA:60172" :=
  ⟨beforeRefusal_7492.rule⟩
def service_7493 : Article "CA:7493" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (recordAddress,servedAsDeficiency) := q
    recordAddress && servedAsDeficiency)⟩
def service_60173 : Article "CA:60173" :=
  ⟨service_7493.rule⟩
def permitCause_7505 : Article "CA:7505" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (noncompliantRuleOrStatute,dueProcedure) := q
    noncompliantRuleOrStatute && dueProcedure)⟩
def permitCause_60180 : Article "CA:60180" :=
  ⟨permitCause_7505.rule⟩
def inactivity_7506 : Article "CA:7506" :=
  ⟨onFacts (fun q : Licensee × Bool =>
    let (kind,coveredActivity) := q
    inactiveRevoke false kind coveredActivity)⟩
def inactivity_60181 : Article "CA:60181" :=
  ⟨onFacts (fun q : Licensee × Bool =>
    let (kind,coveredActivity) := q
    inactiveRevoke true kind coveredActivity)⟩
def showCause_7507 : Article "CA:7507" :=
  ⟨onFacts (fun q : Bool × Date =>
    let (noticeAsDeficiency,day) := q
    if noticeAsDeficiency && day.valid then some (California.Statute.plusDays 10 day) else none)⟩
def showCause_60182 : Article "CA:60182" :=
  ⟨showCause_7507.rule⟩
def opportunity_7508 : Article "CA:7508" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (surrendered,cause,opportunity) := q
    (surrendered,cause && opportunity))⟩
def opportunity_60183 : Article "CA:60183" :=
  ⟨opportunity_7508.rule⟩
def remainingStock_7509 : Article "CA:7509" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Nat =>
    let (revoked,canceled,ceased,necessaryForPayment,gallonsPossessedOrOwned) := q
    if (revoked || canceled || ceased) && necessaryForPayment then gallonsPossessedOrOwned else 0)⟩
def remainingStock_60184 : Article "CA:60184" :=
  ⟨remainingStock_7509.rule⟩
def restorePermit_7510 : Article "CA:7510" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Nat × Bool =>
    let (revoked,arrearsPaid,compliant,feePaid,refundException) := q
    (restore revoked arrearsPaid compliant feePaid,refundException))⟩
def restorePermit_60185 : Article "CA:60185" :=
  ⟨restorePermit_7510.rule⟩
def restorePermit_8707 : Article "CA:8707" :=
  ⟨restorePermit_7510.rule⟩
def revoked_7511 : Article "CA:7511" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (operatesHere,revoked) := q
    operatesHere && revoked)⟩
def revoked_60186 : Article "CA:60186" :=
  ⟨revoked_7511.rule⟩
def listAgents_7520 : Article "CA:7520" :=
  ⟨direct (fun licensingRequired : Bool => licensingRequired)
    (fun _ => "Furnish all in-state agent names and addresses, business locations and further information required by the agency.")⟩
def listAgents_60190 : Article "CA:60190" :=
  ⟨listAgents_7520.rule⟩
end TaxLaw.FuelSale
