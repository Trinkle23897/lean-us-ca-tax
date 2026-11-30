import TaxLaw.TrustRestraint
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.ReturnsAndCollectionLaw
open Lean
open Merchants Procedure
deriving instance Repr, ToJson, FromJson for CollectionDates, Restraint, LevyPayment, WithheldEarnings

def supportedClock (q : CollectionDates) (d : Date) :=
  q.defaultOrDebtWasDueOn.valid && d.valid && q.defaultOrDebtWasDueOn.stamp≤d.stamp &&
  [q.mostRecentAbstract,q.lastRecordedOrFiledLien].all
     fun a => !a.any (fun t => !t.valid || d.stamp<t.stamp)

inductive WithholdFacts where
  | freeze (x : Restraint) (affectedJointOrThirdPartyProtectedUnderB : Bool)
      (depositoryWithCurrentAddress : Bool) (reasonableNoticeCost : Nat)
  | payment (x : LevyPayment)
  | employer (x : WithheldEarnings) (assessmentDay : Option Date)
  deriving Repr, ToJson, FromJson

inductive Restriction where
  | inapplicable
  | discloseAndHold (holdSums lossLiability : Nat)
      (institutionProtected mustNotifyByMail : Bool) (maxNoticeCents : Nat)
  | remitUnderWrit (amount : Nat)
  | delayedWages (remitBy assessmentBefore : Date) (employerLiable : Nat)
       (interestFrom : Option Date) (suspendEmployeeCollection : Nat)
       (backdateExclusiveCredit : Option (Date × Nat))
  deriving Repr, ToJson, DecidableEq

/-- Liability from a transfer on the day queried. Prior breaches and their
    liability are separate events. -/
def bankRelease (q : Restraint) :=
   min (frozen q) (min (q.wrongReleaseCausingLossSolely.getD 0) q.dueAllCents)

def holdAmounts (k : String) : ProcedureRule WithholdFacts Restriction
  | .freeze q immune addresses cost => do
    guard (k=="6702" && supportedClock q.clock q.personalOrFirstClassToHolderOn)
    let hold := frozen q
    let mustNotify := hold>0 && addresses
    return ⟨needsFreeze q,hold==0,.inapplicable,
       .discloseAndHold hold (bankRelease q) immune mustNotify (if mustNotify then min 300 cost else 0),
       .discloseAndHold 0 0 false false 0⟩
  | .payment q => do
    guard (k=="6703" && q.received.valid && q.paymentDay.valid)
    return .onlyWhen (recurring q) .inapplicable (.remitUnderWrit (min q.balanceDemanded q.paymentCents))
  | .employer q assessed => do
    guard (k=="6704" && q.noticeDay.valid && q.firstWithheld.valid &&
      q.firstWithheld.stamp≤q.noticeDay.stamp && !assessed.any (fun d => !d.valid))
    let remit := California.Statute.plusDays 15 q.noticeDay
    let expire := months q.firstWithheld 84
    let justified := q.failedToRemitAfter15Days &&
                assessed.any (fun a => remit.stamp<a.stamp && a.stamp<expire.stamp)
    guard (!q.employerDeterminationFinalAndPayable || justified)
    let liable := if q.failedToRemitAfter15Days then q.unremitted else 0
    let interest := if justified then some q.firstWithheld else none
    let stay := if q.withdrawnOrRevisedAndTaxpayerNotified then 0 else q.unremitted
    return ⟨q.determinedOnTaxpayerEvidence,q.employerDeterminationFinalAndPayable,.inapplicable,
         .delayedWages remit expire liable interest stay none,
         .delayedWages remit expire liable interest 0 (some (q.firstWithheld,q.unremitted))⟩

theorem hold_and_release (q : Restraint) (bank : q.bankOrSavings) :
    frozen q≤2*q.dueAllCents ∧ bankRelease q≤q.dueAllCents ∧
    (60≤q.daysSinceReceipt ∨ q.consented → frozen q=0) := by
  simp [bankRelease,frozen,bank];grind

def accountHold (day : Nat) : WithholdFacts :=
  .freeze ⟨true,⟨⟨2025,1,20⟩,none,none⟩,⟨2025,3,31⟩,false,true,true,day,false,
     100000,850000,some 250000⟩ true true 500

def employerWithholding (final : Bool) : WithholdFacts :=
   .employer ⟨true,⟨2024,12,10⟩,⟨2025,2,1⟩,true,12000,final,false⟩ (some ⟨2025,2,17⟩)

theorem two_caps_on_deposit :
    resolve (holdAmounts "6702") (accountHold 59)=some (.discloseAndHold 200000 100000 true true 300) ∧
    resolve (holdAmounts "6702") (accountHold 60)=some (.discloseAndHold 0 0 false false 0) :=
  by decide +kernel

theorem amounts_held (k : String) (x : WithholdFacts) (v : Restriction) :
    resolve (holdAmounts k) x=some v ↔ permits (holdAmounts k) x v :=
  prescribed_effect (holdAmounts k) x v
end TaxLaw.ReturnsAndCollectionLaw
