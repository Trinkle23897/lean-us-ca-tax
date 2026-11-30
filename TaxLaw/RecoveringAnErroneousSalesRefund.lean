import TaxLaw.EarlyHiring
import TaxLaw.SalesRefund
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.ReturnsAndCollectionLaw
open Lean
open Procedure Merchants
deriving instance Repr, FromJson, ToJson for WrongPayment,Merchants.Alternative
deriving instance Repr, DecidableEq, ToJson for Procedure.Recovery

/-- The source of the refund determines the clock. Approval and
    certification can occur in different quarters. -/
inductive SalesRecovery where
  | equipment (q : Merchants.Alternative) (requestedCents : Nat)
  | recover (erroneous : WrongPayment) (certifiedOrApproved : Date)
  | venue (action6961 courtOrdersChange agConsents : Bool)
  | prosecutor (action6961 : Bool)
  | grace (action6961 : Bool) (actionDay : Date) (noCauseExceptFiling : Bool) (notice : Option Date)
  | smogFee (paidFormerFee : Bool) (fee penalty vehicleCodeInterest : Nat)
  | smogFund (day : Date) (unencumberedDollars : Nat)
  deriving Repr, ToJson, FromJson

inductive SalesResponse where
  | noAuthorityHere
  | inLieuFromGeneralFundListForFTB (waiveCreditCents refundCents interest : Nat)
  | agencyAlternative (powers : Procedure.Recovery)
  | mayRecoverInLieu (amount : Nat) (lastAbsentFraud : Date) (deficiencyArticles : List String)
  | trialPlace (county : String)
  | litigationRules (duties : List String)
  | noInterestUntil (day : Option Date)
  | returnFromSmogAccount (totalCents : Nat)
  | generalFundTransfer (originalToDMV balanceBackDollars : Nat)
  deriving Repr, DecidableEq, ToJson

def salesRecoveryRule (k : String) : ProcedureRule SalesRecovery SalesResponse
  | .equipment x cents => do
    guard (k=="6902.2" && x.earliestCouldClaim.valid && x.claimOn.valid)
    let eligible := x.qualifies17053_49or23649PaidReimbursementOrUse &&
      x.prescribedFormProofAndTaxReturnCopy && x.irrevocableWaiver && x.earliestCouldClaim.stamp≤x.claimOn.stamp
    let allowed := min x.usableNow x.taxAfterCredits
    return ⟨eligible,cents>allowed,.noAuthorityHere,.inLieuFromGeneralFundListForFTB cents cents 0,.noAuthorityHere⟩
  | .recover x whenRecorded => do
    guard ((k=="6961" || k=="6902.2") && whenRecorded.valid &&
      x.warrantOrCreditDate.valid && x.proposedDeficiencyDate.valid &&
      whenRecorded.stamp≤x.proposedDeficiencyDate.stamp &&
      x.warrantOrCreditDate.stamp≤x.proposedDeficiencyDate.stamp)
    -- Certification to Controller for §6961. Refund approval for §6902.2.
    let v := branch recoverSales (x,whenRecorded)
    return ⟨recoverSales.trigger (x,whenRecorded),k=="6902.2",.noAuthorityHere,
      .agencyAlternative v,.mayRecoverInLieu v.alternativeAgencyRecovery
         v.withoutFraudLastDeficiencyDate v.permittedDeficiencyArticles⟩
  | .venue action change agrees => do
    guard (k=="6962")
    return .onlyWhen action .noAuthorityHere (.trialPlace (branch trialPlace (change,agrees)))
  | .prosecutor action => do
    guard (k=="6963")
    return .onlyWhen action .noAuthorityHere (.litigationRules litigationDuties)
  | .grace action day clear notice => do
    guard (k=="6964" && day.valid && !notice.any (fun d => !d.valid))
    let g : Grace := ⟨"6961",day,clear,notice.map civilDay⟩
    let covered := action && (refundGrace "6961" 19990701).trigger g
    return .onlyWhen covered .noAuthorityHere (.noInterestUntil (notice.map (California.Statute.plusDays 30)))
  | .smogFee old fee fine interest => do
    guard (k=="6909")
    return .onlyWhen old .noAuthorityHere (.returnFromSmogAccount (fee+fine+interest))
  | .smogFund day free => do
    guard (k=="6909" && day.valid)
    return .onlyWhen (day.stamp≥20040630) (.generalFundTransfer 665261000 0)
      (.generalFundTransfer 665261000 free)

def splitQuarters (certified fraud : Bool) : SalesRecovery :=
  .recover ⟨243600,⟨2005,5,1⟩,⟨2008,6,1⟩,fraud⟩
    (if certified then ⟨2005,4,1⟩ else ⟨2005,3,31⟩)

theorem certification_or_approval :
  resolve (salesRecoveryRule "6961") (splitQuarters true false)=
    some (.agencyAlternative ⟨true,243600,243600,["6481","6536"],⟨2008,7,31⟩⟩) ∧
  resolve (salesRecoveryRule "6902.2") (splitQuarters false false)=
    some (.mayRecoverInLieu 243600 ⟨2008,4,30⟩ []) ∧
  resolve (salesRecoveryRule "6902.2") (splitQuarters false true)=
    some (.mayRecoverInLieu 243600 ⟨2008,4,30⟩ ["6481","6536"]) :=
  by decide +kernel

def electRefund (n : Nat) : SalesRecovery :=
  .equipment ⟨true,true,true,⟨2005,3,31⟩,⟨2005,4,1⟩,180000,150000,none,false⟩ n

theorem no_double_credit :
  resolve (salesRecoveryRule "6902.2") (electRefund 150000)=
    some (.inLieuFromGeneralFundListForFTB 150000 150000 0) ∧
  resolve (salesRecoveryRule "6902.2") (electRefund 150001)=some .noAuthorityHere :=
  by decide +kernel

theorem recapture_and_refund (k : String) (x : SalesRecovery) (v : SalesResponse) :
    resolve (salesRecoveryRule k) x=some v ↔ permits (salesRecoveryRule k) x v :=
  prescribed_effect (salesRecoveryRule k) x v
end TaxLaw.ReturnsAndCollectionLaw
