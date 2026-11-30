import TaxLaw.CountyDocuments
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.RealEstateLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open Parcel (TaxOffice OfficialCopy ShortName)
deriving instance Repr, ToJson, FromJson for TaxOffice, OfficialCopy, ShortName

inductive RecordTask where
  | shorten (name : ShortName)
  | supervise (taxSaleDeedOrRedemption : Bool)
  | title (coveredTitleSuit : Bool) (agency : TaxOffice) (propertyCounty : String)
  | copy (item : OfficialCopy) (specificallyBarredByLaw : Bool)
  | certify (boardLawfullySetActualReasonableCost : Option Nat)
  | record (agency : TaxOffice) (localEnactment comparableInstrument feesPaid deedToAgency : Bool)
  | lienProceeds (statutoryAssessmentReceipt satisfied : Bool)
  | audit (reviewer examined : TaxOffice) (distinct sharedApportionment : Bool)
  | policy
  deriving Repr, ToJson, FromJson

inductive RecordEffect where
  | outside
  | abbreviate (mayUse : Bool) (assessorFurnishesOtherList : Bool)
  | controllerSupervisesMayBindCountyOfficials
  | serveTaxCollector (county : String)
  | agencyGoverningBodyCounselAndComparableLocalProvisions
  | chargeToCountyGeneralFund (cents : Nat)
  | chargeForCertificateOfTaxesPaid (cents : Nat)
  | recorderMustComplyLikeCounty (forwardDuplicate : Bool)
  | reportAnnuallyToAssessorPerParcel (mandatoryFields : List String)
  | mayAuditAndAgreeToAcceptOneReport (accountingOfficer : String)
  | boardToPromoteStatewideUniformity
  deriving Repr, ToJson, DecidableEq

def copyCharge : OfficialCopy → Nat
  | .photograph cost => 100+cost
  | _ => 100

def symbolsAllowed (n : ShortName) :=
  n.townshipRangeSectionOrPart || (n.approved &&
    (n.eachPageExplainedOrRefersToThisVolumeList || n.adopted109_6AndPublicListAtCollector))

def recording : String → RecordTask → Option (Resolution RecordEffect)
  | "156",.shorten n => some (.onlyWhen (symbolsAllowed n) (.abbreviate false false)
     (.abbreviate true (!n.townshipRangeSectionOrPart)))
  | "158",.supervise x => some (.onlyWhen x .outside .controllerSupervisesMayBindCountyOfficials)
  | "160",.title filing a situs =>
    some (.onlyWhen (filing && a == .county) .outside (.serveTaxCollector situs))
  | "163.5",.title filing a _ =>
    some (.onlyWhen (filing && a != .county) .outside .agencyGoverningBodyCounselAndComparableLocalProvisions)
  | "162",.copy item barred =>
    some ⟨true,barred,.outside,.chargeToCountyGeneralFund (copyCharge item),.outside⟩
  | "162.1",.certify fee =>
    fee.map fun n => .onlyWhen true .outside (.chargeForCertificateOfTaxesPaid n)
  | "162.5",.record a ordinance comparable paid deed =>
    some (.onlyWhen (a != .county && ordinance && comparable && paid) .outside
                           (.recorderMustComplyLikeCounty (deed && a != .state)))
  | "163",.lienProceeds covered done =>
    let extra := if done then ["date","payment in satisfaction","payor"] else []
    some (.onlyWhen covered .outside
        (.reportAnnuallyToAssessorPerParcel (["original lien","current principal balance"] ++ extra)))
  | "164",.audit a b distinct apportioned =>
    some (.onlyWhen (distinct && a != .state && b != .state && apportioned) .outside
                                (.mayAuditAndAgreeToAcceptOneReport (Parcel.accounting a)))
  | "169",.policy => some (.onlyWhen true .outside .boardToPromoteStatewideUniformity)
  | _,_ => none

theorem fee_except_where_barred (c : OfficialCopy) :
   resolve (recording "162") (.copy c true)=some .outside ∧
   resolve (recording "162") (.copy c false)=some (.chargeToCountyGeneralFund (copyCharge c)) :=
   ⟨rfl,rfl⟩

theorem state_cannot_audit_here (b : TaxOffice) :
    resolve (recording "164") (.audit .state b true true)=some .outside := rfl

theorem use_of_symbols (n : ShortName) :
    symbolsAllowed n ↔ n.townshipRangeSectionOrPart ∨ n.approved ∧
       (n.eachPageExplainedOrRefersToThisVolumeList ∨ n.adopted109_6AndPublicListAtCollector) := by
  simp [symbolsAllowed]

theorem county_records (k : String) (x : RecordTask) (v : RecordEffect) :
    resolve (recording k) x=some v ↔ permits (recording k) x v :=
  prescribed_effect (recording k) x v
end TaxLaw.RealEstateLaw
