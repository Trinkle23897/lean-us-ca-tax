import TaxLaw.CollectorChoice
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.ReturnsAndCollectionLaw
open Lean
open Merchants Procedure
deriving instance Repr, ToJson, FromJson for Cost, Exchange
deriving instance Repr, ToJson, DecidableEq for Charge

inductive CollectionScope where
 | receiptList (stateCollections : List Nat)
 | furtherProcess (underThisChapter : Bool) (otherLawfulRemedies : List String)
 | privateService (outsideStateIdentificationOrRecovery : Bool) (referredWithApproval : Bool)
     (addCompensation : Option Nat)
 | partnership (writtenAtPermitApplication assetsInPartnershipName : Bool)
 | warning (q : Cost)
 | employerTransmission (servedOn : Date) (coveredDocument employerConsents : Bool)
 | agreement (facts : Exchange) (referredAmount : Nat)
 deriving Repr, ToJson, FromJson

inductive Authority where
 | inapplicable
 | boardReportsControllerRecords (collected : Nat)
 | preserved (otherActions : List String)
 | mayActForPeople
 | mayContractAndShareNecessaryData (litigateInBoardName : Bool) (extra : Nat)
 | subjectTo16307cd (binding : Bool)
 | recoveryFee (duty : Charge)
 | mayServeElectronically (outbound permittedEmployerReturn : Bool)
 | authorizeDelinquentCollections (litigateInBoardName : Bool)
 | mayReciprocate (enforceAsFinal : Option Nat) (creditAgainstSalesTax : Nat)
 deriving Repr, ToJson, DecidableEq

def reciprocalCollection (x : Exchange) (n : Nat) :=
  Authority.mayReciprocate
     (if x.referredUnderReciprocity && x.writtenNotice then some n else none) 0

def collectionScope (k : String) : ProcedureRule CollectionScope Authority
 | .receiptList amounts => do
   guard (k=="6826")
   return .onlyWhen true .inapplicable (.boardReportsControllerRecords amounts.sum)
 | .furtherProcess covered actions => do
   guard (k=="6827" || k=="6828")
   return .onlyWhen covered .inapplicable
       (if k="6827" then .preserved actions else .mayActForPeople)
 | .privateService outside approval feeAdded => do
   guard (k=="6830")
   return .onlyWhen outside .inapplicable (.mayContractAndShareNecessaryData approval (feeAdded.getD 0))
 | .partnership furnished holds => do
   guard (k=="6831")
   return ⟨true,furnished && holds,.inapplicable,.subjectTo16307cd false,.subjectTo16307cd true⟩
 | .warning c => do
   guard (k=="6833" && !c.mailedWarningThatIncludesFee.any (fun d => !d.valid))
   return ⟨fee.trigger c,fee.exception c,.inapplicable,
           .recoveryFee (fee.ordinary c),.recoveryFee (fee.special c)⟩
 | .employerTransmission received covered consent => do
   guard (k=="6834" && received.valid)
   return .onlyWhen (covered && received.year≥2024) .inapplicable (.mayServeElectronically consent true)
 | .agreement q n => do
   guard (k=="6835" || k=="6850")
   if k="6835" then
     return ⟨q.irsOrStateWithSimilarTax,q.netDisplacement6835c,.inapplicable,
             .authorizeDelinquentCollections q.boardAllowsLitigation,.inapplicable⟩
   return .onlyWhen (q.irsOrStateWithSimilarTax && q.agreementUnder6835)
      .inapplicable (reciprocalCollection q n)

theorem reciprocal_notice (q : Exchange) (n a c : Nat) :
    reciprocalCollection q n = .mayReciprocate (some a) c ↔
      q.referredUnderReciprocity ∧ q.writtenNotice ∧ n=a ∧ c=0 := by
  simp [reciprocalCollection];grind

def stateRecovery (notified : Bool) : CollectionScope :=
  .agreement ⟨true,false,true,true,true,notified⟩ 800000

theorem collection_agency_power (k : String) (x : CollectionScope) (v : Authority) :
    resolve (collectionScope k) x=some v ↔ permits (collectionScope k) x v :=
  prescribed_effect (collectionScope k) x v
end TaxLaw.ReturnsAndCollectionLaw
