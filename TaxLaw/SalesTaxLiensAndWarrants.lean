import TaxLaw.StateCollectionAction
import TaxLaw.FundsHeldForCollection
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.ReturnsAndCollectionLaw
open Lean
open Merchants Procedure
deriving instance Repr, ToJson, FromJson for Merchants.Abstract

inductive Enforcement where
 | certificate (q : Claim)
 | judgment (q : Merchants.Abstract)
 | execute (judgment boardRequested : Bool)
 | release (q : Release)
 | priority (q : Rank)
 | delinquent (q : Attachment)
 | issueWarrant (q : CollectionDates) (issued : Date) (authorizedIssuerRecipient : Bool)
        (workingDaysFromReceiptToLevy : Option Nat)
 | costs (servicesUnderWarrant : Bool) (ordinaryWritCost approvedPublicationCost : Nat)
 deriving Repr, ToJson, FromJson

inductive InterestInProperty where
 | noRightHere
 | mayFileForJudgmentInAnyCounty (amount : Nat) (sufficientCertificate : Bool)
 | clerkMustEnterForState (amount : Nat) (onFiling : Date)
 | countyRealtyJudgmentLien (fromDay throughDay : Date)
 | issueExecutionAndCivilSale
 | lienDecision (release subordinate certificateConclusiveAsStated : Bool)
 | stateSatisfiedFirst
 | stateLienPerfected (day : Date) (taxAndCharges : Nat)
 | writOfExecution (workingDays : Nat) (timely : Option Bool)
 | boardMayPayOrAdvance (amount : Nat)
 | collectExpensesFromObligor (amount : Nat)
 deriving Repr, ToJson, DecidableEq

def validBasis : LienDate → Bool
  | .disclosed r d => r.valid && d.valid
  | .otherFinal d | .jeopardyMailedOrIssued d => d.valid

def enforcementRule (k : String) : ProcedureRule Enforcement InterestInProperty
 | .certificate x => do
   guard ((k=="6736" || k=="6737") && x.filingDay.valid && x.unpaidDue.valid)
   let amount := combined x
   let canFile := amount>0 && withinMonths x.unpaidDue 120 x.filingDay
   if k="6736" then
      return .onlyWhen canFile .noRightHere (.mayFileForJudgmentInAnyCounty amount x.completeCertificateFiled)
   return .onlyWhen (canFile && x.completeCertificateFiled) .noRightHere
       (.clerkMustEnterForState amount x.filingDay)
 | .judgment x => do
   guard (k=="6738" && x.judgment.valid && x.initiallyRecorded.valid &&
        ![x.lastValidExtension,x.laterRecording].any
           (fun opt => opt.any (fun d => !d.valid || d.stamp<x.initiallyRecorded.stamp)))
   let recorded := withinMonths x.judgment 120 x.initiallyRecorded
   return ⟨recorded && x.ownedRealPropertyInRecordingCounty,x.discharged,
     .noRightHere,.countyRealtyJudgmentLien x.initiallyRecorded (recordEnd x),.noRightHere⟩
 | .execute judgment request => do
   guard (k=="6739")
   return .onlyWhen (judgment && request) .noRightHere .issueExecutionAndCivilSale
 | .release x => do
   guard (k=="6740")
   let (release,sub,conclusive) := options x
   return .onlyWhen true .noRightHere (.lienDecision release sub conclusive)
 | .priority x => do
   guard (k=="6756")
   return .onlyWhen (preferred x) .noRightHere .stateSatisfiedFirst
 | .delinquent x => do
   guard (k=="6757" && validBasis x.basis)
   return ⟨x.unpaidWhenDueTotalIncludingCosts>0,x.section362StayAtThatDate,.noRightHere,
           .stateLienPerfected (starts x.basis) x.unpaidWhenDueTotalIncludingCosts,.noRightHere⟩
 | .issueWarrant q day authorized delay => do
   guard (k=="6776" && supportedClock q day)
   return .onlyWhen (authorized && day.stamp≤(through q).stamp) .noRightHere
     (.writOfExecution 5 (delay.map fun n => decide (n≤5)))
 | .costs service ordinary publication => do
   guard (k=="6777" || k=="6778")
   let sum := ordinary+publication
   return .onlyWhen service .noRightHere
     (if k="6777" then .boardMayPayOrAdvance sum else .collectExpensesFromObligor sum)

theorem release_without_subordination (x : Release) :
    (options x).1=true ∧ (options x).2.1=false ↔
      x.unenforceableIncludingInterest ∧ x.sufficientlySecuredElsewhere=false ∧
        x.collectionNotJeopardized=false := by simp [options];grind

def debtFile := Enforcement.certificate ⟨⟨2017,6,1⟩,⟨2025,6,1⟩,200000,40000,20000,true⟩
def stateLien (stay : Bool) :=
  Enforcement.delinquent ⟨.disclosed ⟨2025,6,2⟩ ⟨2025,5,31⟩,260000,stay⟩

theorem use_later_and_respect_stay :
  resolve (enforcementRule "6757") (stateLien true)=some .noRightHere ∧
  resolve (enforcementRule "6757") (stateLien false)=
    some (.stateLienPerfected ⟨2025,6,2⟩ 260000) := by decide +kernel

theorem claim_and_execution (k : String) (x : Enforcement) (v : InterestInProperty) :
    resolve (enforcementRule k) x=some v ↔ permits (enforcementRule k) x v :=
  prescribed_effect (enforcementRule k) x v
end TaxLaw.ReturnsAndCollectionLaw
