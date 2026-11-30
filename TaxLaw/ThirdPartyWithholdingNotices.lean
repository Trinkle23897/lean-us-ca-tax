import TaxLaw.ThirdPartyFreeze
import TaxLaw.PublicTaxWarrants
import TaxLaw.PropertyWithholdingOrders

namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)
open HouseholdCreditsLaw (ServiceMethod)

inductive FinancialHolder where
  | bank | savingsAndLoan | creditUnion | otherDepository | otherFinancial | nonfinancial
  deriving DecidableEq, Repr, ToJson, FromJson
structure ReceivingOffice where
  actual : String
  whereAssetsHeld : String
  agencyRecord : String
  designated : Option String
  deriving Repr, ToJson, FromJson
def officeMatches (a : ReceivingOffice) (mayDesignate mayUseRecord : Bool) :=
  !a.actual.isEmpty &&
    if mayDesignate && a.designated.isSome then a.designated == some a.actual
    else a.actual == a.whereAssetsHeld || (mayUseRecord && a.actual == a.agencyRecord)

structure HolderNotice where
  obligationUnderPart : Bool
  supplierOfMotorFuel : Bool
  userUnderFuelTax : Bool
  unpaid : ExciseSecurity.Amounts
  delinquentFrom : Option Date
  determinationRemainsUnpaid : Bool
  lastLienNotice7171 : Option Date
  lastRecordedAbstract : Option (String × Date)
  lastRecordedCopy : Option (String × Date)
  issuer : Agency
  method : ServiceMethod
  given : Date
  received : Option Date
  hasDebtorsCreditsOrPersonalPropertyOrOwesDebt : Bool
  stateOfficerDepartmentOrAgency : Bool
  alreadyPresentedClaimToController : Bool
  holder : FinancialHolder
  office : ReceivingOffice
  statesAmountsInterestAndPenalties : Bool
  assetsCoveredAtReceiptCents : Nat
  consent : Option (Agency × Date)
  deriving Repr, ToJson, FromJson
def holdAuthority (basis : String) : Agency :=
  if basis == "7851" then .controller else if basis == "41120" then .department else .board
def yearsToNotify (basis : String) :=
  if basis == "7851" then 10 else if basis == "11451" then 4
  else if basis == "40151" || basis == "41120" then 5 else 3
def noticeYearsFromLien (basis : String) :=
  if basis == "40151" || basis == "41120" then 0
  else if ["45601","46402","50132"].contains basis then 3 else 10
def abstractSource (basis : String) : Option String :=
  match basis with
  | "11451" => some "11495" | "38502" => some "38523" | "6702" => some "6738"
  | "43441" => some "43412" | "32381" => some "32362" | _ => none
def recordedInTime (basis : String) (doc : Option (String × Date)) (servedOn : Date) :=
  doc.any fun (s,d) => some s == abstractSource basis && timeFrom (some d) 10 servedOn
def notifyInTime (basis : String) (q : HolderNotice) :=
  timeFrom q.delinquentFrom (yearsToNotify basis) q.given ||
    timeFrom q.lastLienNotice7171 (noticeYearsFromLien basis) q.given ||
    recordedInTime basis q.lastRecordedAbstract q.given ||
    (["43441","32381"].contains basis && recordedInTime basis q.lastRecordedCopy q.given)
def mayNotifyHolder (basis : String) (q : HolderNotice) :=
  let debt := q.determinationRemainsUnpaid ||
    q.delinquentFrom.any (fun d => d.valid && d.stamp ≤ q.given.stamp)
  q.obligationUnderPart && (basis != "7851" || q.supplierOfMotorFuel) &&
    (basis != "8952" || q.userUnderFuelTax) && debt && ExciseSecurity.full q.unpaid > 0 &&
    q.issuer == holdAuthority basis && q.method != .electronic && notifyInTime basis q &&
    q.hasDebtorsCreditsOrPersonalPropertyOrOwesDebt &&
    !(q.stateOfficerDepartmentOrAgency && q.alreadyPresentedClaimToController)
def combinedNotice (basis : String) := ["11451","38502","6702"].contains basis
def institutionLimited (basis : String) (q : HolderNotice) :=
  q.holder == .bank || (combinedNotice basis && q.holder == .savingsAndLoan)
def bankNoticeCorrect (basis : String) (q : HolderNotice) :=
  q.statesAmountsInterestAndPenalties && officeMatches q.office (basis == "55201") (basis == "55201")
def bankMultiple (basis : String) :=
  if ["43441","45601","46402","50132","55201"].contains basis then 1 else 2
def startOfFreeze (basis : String) (q : HolderNotice) : Option Date := do
  let received ← q.received
  guard (mayNotifyHolder basis q && received.valid && q.given.stamp ≤ received.stamp)
  guard (!institutionLimited basis q || bankNoticeCorrect basis q)
  return received
def endOfFreeze (basis : String) (q : HolderNotice) : Option Date := do
  let first ← startOfFreeze basis q
  let last := California.Statute.plusDays 60 first
  match q.consent with
  | some (issuer,day) =>
      if issuer != holdAuthority basis then return last
      guard day.valid
      return Procedure.earlier last (some day)
  | none => return last
def restrictedAt (basis : String) (q : HolderNotice) (day : Date) :=
  let ongoing := day.valid && (startOfFreeze basis q).any (fun d => d.stamp ≤ day.stamp) &&
    (endOfFreeze basis q).any (fun last => day.stamp < last.stamp)
  ExciseSecurity.restricted (bankMultiple basis) ongoing (institutionLimited basis q)
    (bankNoticeCorrect basis q) (ExciseSecurity.full q.unpaid) q.assetsCoveredAtReceiptCents

structure RestrainedTransfer where
  notice : HolderNotice
  onDay : Date
  restrictedPropertyDisposedOrDebtPaidCents : Nat
  unrecoveredDebtCents : Nat
  transferSoleCauseOfNonrecovery : Bool
  -- For the immunity and mailing rules, examine one claimant at a time.
  withheldOnReceipt : Bool
  sharedOrThirdPartyPropertyWithoutDebtorInterest : Bool
  deliveredToDefaultingTaxpayer : Bool
  namedOnCoveredProperty : Bool
  currentAddressAvailable : Bool
  personReceivedInstitutionNotice : Bool
  reasonableServiceChargeCents : Nat
  deriving Repr, ToJson, FromJson
def stateTransferDamages (basis : String) (p : RestrainedTransfer) :=
  ExciseSecurity.damage (restrictedAt basis p.notice p.onDay)
    p.restrictedPropertyDisposedOrDebtPaidCents
    (min p.unrecoveredDebtCents (ExciseSecurity.full p.notice.unpaid))
    p.transferSoleCauseOfNonrecovery
def institutionHeld (basis : String) (p : RestrainedTransfer) :=
  p.withheldOnReceipt && p.notice.received.any (fun d => restrictedAt basis p.notice d > 0)
def institutionShield (basis : String) (p : RestrainedTransfer) :=
  [FinancialHolder.bank,.savingsAndLoan,.creditUnion].contains p.notice.holder &&
    institutionHeld basis p && p.sharedOrThirdPartyPropertyWithoutDebtorInterest &&
    !p.deliveredToDefaultingTaxpayer

inductive FreezeStage where
  | notify | prevent | report | damages | combined
def restraintRows (src basis : String) (stage : FreezeStage) (p : RestrainedTransfer) : Plan Effect :=
  let q := p.notice
  let name := agencyName (holdAuthority basis)
  let mayServe := mayNotifyHolder basis q
  let last := endOfFreeze basis q
  let notified := (startOfFreeze basis q).isSome
  let value := restrictedAt basis q p.onDay
  let bankRule := institutionLimited basis q
  let cost := stateTransferDamages basis p
  let recordOnly := !timeFrom q.delinquentFrom (yearsToNotify basis) q.given &&
     !timeFrom q.lastLienNotice7171 (noticeYearsFromLien basis) q.given
  let serve := [
    clause mayServe False (Effect.instruction (name ++ " may give notice personally or by first-class mail to the holder or debtor.")),
    clause (mayServe && recordOnly && (basis == "43441" || basis == "11451")) False
      (.review "Verify historical judgment authority or abstract. §43412 is absent from the snapshot and §11495 provides for a certificate.") ]
  let hold := [
    clause (value > 0) False (Effect.instruction "No transfer or disposition of covered property or debts held upon receipt."),
    clause notified False (.cents value),
    clause last.isSome False (.deadline (last.getD p.onDay)),
    clause (notified && last.isNone) False (.review "Verify the agency consent date.")]
  let report := directRow notified ("Immediately advise the " ++ name ++ " of all covered credits, property and debts.")
  let branch := [
    clause (mayServe && bankRule && !bankNoticeCorrect basis q) False
       (Effect.instruction "Verify branch delivery and statement of amount, interest and penalty before enforcing."),
    clause (mayServe && bankRule && bankNoticeCorrect basis q) False (.instruction "Branch and amount conditions satisfied.")]
  let maximum := [clause (notified && bankRule) False (Effect.cents (bankMultiple basis * ExciseSecurity.full q.unpaid))]
  let damages := [clause (cost > 0) False (Effect.instruction "Holder liable to the state for debt unrecoverable solely due to the disposition."),
                  clause (cost > 0) False (.cents cost)]
  let notify := institutionHeld basis p && p.namedOnCoveredProperty &&
    q.holder != .nonfinancial && q.holder != .otherFinancial && p.currentAddressAvailable
  let supplement := [
    clause notify False (Effect.instruction "Send this owner first-class notice of the reason for withholding, amount and remittance date."),
    clause (notify && p.personReceivedInstitutionNotice) False (.instruction "A reasonable service charge may be assessed to this recipient's deposit, credits or property."),
    clause (notify && p.personReceivedInstitutionNotice) False (.cents (min 300 p.reasonableServiceChargeCents))]
  let shield := directRow (institutionShield basis p) "No liability to interested claimants for withholding this joint or third-party property."
  ⟨src,match stage with
    | .notify => [serve] | .prevent => [hold] | .report => [report ++ branch ++ maximum]
    | .damages => [damages]
    | .combined => [serve ++ hold ++ report,branch ++ shield,supplement,maximum ++ damages]⟩

def heldFunds : HolderNotice :=
  ⟨true,true,true,⟨900,80,20⟩,some ⟨2024,12,3⟩,false,none,none,none,.board,.firstClass,
    ⟨2025,3,1⟩,some ⟨2025,3,3⟩,true,false,false,.bank,⟨"A","A","A",none⟩,true,1700,none⟩
def lateTransfer : RestrainedTransfer :=
  ⟨heldFunds,⟨2025,5,1⟩,1600,900,true,true,true,false,true,true,true,400⟩
theorem expiry_suspends_exposure :
    restrictedAt "30311" heldFunds lateTransfer.onDay = 1700 ∧
    restrictedAt "50132" heldFunds lateTransfer.onDay = 1000 ∧
    stateTransferDamages "30311" lateTransfer = 900 ∧
    stateTransferDamages "30311" {lateTransfer with onDay := ⟨2025,5,2⟩} = 0 ∧
    stateTransferDamages "30311" {lateTransfer with transferSoleCauseOfNonrecovery := false} = 0 :=
  by decide +kernel
theorem notice_record_windows :
    let old := {heldFunds with delinquentFrom := some ⟨2012,1,1⟩, lastLienNotice7171 := some ⟨2015,3,1⟩}
    mayNotifyHolder "55201" old ∧ !mayNotifyHolder "50132" old ∧
    !mayNotifyHolder "40151" old ∧ !mayNotifyHolder "30311" {old with given := ⟨2025,3,2⟩} :=
  by decide +kernel
end TaxLaw.StateProcedureLaw
