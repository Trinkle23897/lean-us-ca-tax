import TaxLaw.ExemptionComponents
import TaxLaw.LocalEnergy

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open Levy
deriving instance Repr, ToJson, FromJson for Organization
deriving instance Repr, DecidableEq, ToJson, FromJson for Disclosure

structure LicenseTerms where
  unincorporated : Bool
  taxableActivity : Bool
  recipient : Organization
  multipleJurisdictions : Bool
  fairApportionment : Bool
  allocableHereCents : Nat
  deriving Repr, ToJson, FromJson

namespace LicenseTerms
def countyPower (x : LicenseTerms) := x.unincorporated && x.taxableActivity
def permitted (x : LicenseTerms) := x.countyPower && (!x.multipleJurisdictions || x.fairApportionment) && !shielded x.recipient
def tax (x : LicenseTerms) := if x.permitted then x.allocableHereCents else 0
def rows (x : LicenseTerms) : List EstimateLine :=
  [metTest x.countyPower ++ installmentLine true x.tax,metTest (x.multipleJurisdictions && x.fairApportionment)]
def exemptions (x : LicenseTerms) : List EstimateLine :=
  let p := x.recipient
  [metTest (shielded p && p.incomeGrossOrFlat && p.specifiedClergyOfReligiousOrganizationGranted501c3),
   metTest (shielded p && p.exempt23701d && p.described501c3Nonprofit),metTest p.programServiceCostFee]
end LicenseTerms

structure CustomerPower where
  levy : Energy
  localJurisdiction : Bool
  transitOperator : Bool
  boardEmissionRule : Bool
  negligibleSulfurNitrogen : Bool
  greenhouseStandard : Bool
  matchesDemand : Bool
  parallelGrid : Bool
  eligibleFuel : Bool
  ordinaryUtilitySupply : Bool
  separateFuelTaxCents : Nat
  deriving Repr, ToJson, FromJson
namespace CustomerPower
def derived (x : CustomerPower) : Energy :=
  { x.levy with
    localAgencyOrSpecifiedTransit:=x.levy.localAgencyOrSpecifiedTransit || x.transitOperator
    emissionsPerformanceSizingFuelAndParallelGridRequirements:=
      x.boardEmissionRule && x.negligibleSulfurNitrogen && x.greenhouseStandard &&
      x.matchesDemand && x.parallelGrid && x.eligibleFuel }
def bill (x : CustomerPower) : Option Nat := do
  let a := x.derived
  guard (x.localJurisdiction && a.otherwiseSubjectAndRequirementsChecked && a.date.valid &&
    a.date.year≥2020 && a.source != .other && a.totalElectricalEfficiencyPPM≤1000000)
  let v := if busExemption a || selfExemption a then 0 else a.consumptionBaseCents*a.localRatePPM
  guard (v%1000000==0)
  return v/1000000+x.separateFuelTaxCents
def total (x : CustomerPower) :=
  installmentLine x.bill.isSome (x.bill.getD 0) ++
    missingEstimate x.bill.isNone "Verify the taxing authority, allocation, rate, date and exact cents."
def buses (x : CustomerPower) : List EstimateLine :=
  let a := x.derived
  let q := x.localJurisdiction && busExemption a
  [x.total,metTest x.localJurisdiction,metTest x.transitOperator,metTest (q && a.source== .gas),
   metTest (q && a.source== .electricity)]
def generation (x : CustomerPower) : List EstimateLine :=
  let a := x.derived
  let t := metTest
  [x.total,t x.localJurisdiction,t (a.qualifyingRenewableFacility || efficient a),
   t a.qualifyingRenewableFacility,t (efficient a),t x.boardEmissionRule,t x.negligibleSulfurNitrogen,
   t x.greenhouseStandard,t (a.totalElectricalEfficiencyPPM≥450000),t x.matchesDemand,
   t x.parallelGrid,t x.eligibleFuel,t a.paysAnyApplicableNonrenewableFuelUtilityTax,
   t (x.localJurisdiction && selfExemption a),t (x.ordinaryUtilitySupply && !selfExemption a),
   quarterDate true ⟨2027,1,1⟩]
end CustomerPower

structure UtilityInformation where
  sourceWithinThisSection : Bool
  localAgencyOrActor : Bool
  districtOnly : Bool
  qualifiesAsDistrict : Bool
  requestedBy : Disclosure
  deriving Repr, ToJson, FromJson

namespace UtilityInformation
def covered (x : UtilityInformation) :=
  x.sourceWithinThisSection && x.localAgencyOrActor && (!x.districtOnly || x.qualifiesAsDistrict)
def violation (x : UtilityInformation) (audit : Bool) := x.covered && barred audit x.requestedBy
def penalty (x : UtilityInformation) (audit : Bool) :=
  taxLine (x.violation audit) "Misdemeanor. Court may impose up to $1,000 or one year in county jail or both."
def authorizes (x : UtilityInformation) (p : Disclosure) := metTest (x.covered && p==x.requestedBy)
def computation (x : UtilityInformation) :=
  x.authorizes .customerTaxCalculation ++ x.authorizes .courtProtectedCollection
def returns (x : UtilityInformation) : List EstimateLine :=
  let t := x.authorizes
  [metTest (x.violation false),t .authorizedLocalTaxStaff,t .employeeFurnishingUtility,metTest (!barred false x.requestedBy),
   x.computation,t .reciprocalLocalCalculation,t .grossPublicOwned,metTest x.covered,metTest x.localAgencyOrActor,
   metTest x.qualifiesAsDistrict,x.penalty false,t .energySurchargeAgency,t .gc7927410]
def audits (x : UtilityInformation) : List EstimateLine :=
  let t := x.authorizes
  [metTest (x.violation true),x.penalty true,t .energySurchargeAgency,metTest (!barred true x.requestedBy),
   x.computation,t .reciprocalLocalCalculation,t .grossPublicOwned,metTest x.covered,metTest x.localAgencyOrActor,
   metTest x.qualifiesAsDistrict,t .gc7927410 ++ t .gc7925000]
end UtilityInformation

def licenseCase (service : Bool) : LicenseTerms :=
  ⟨true,true,⟨service,false,false,true,true⟩,true,true,30000⟩
def localPower (year ppm : Nat) : CustomerPower :=
  ⟨{generator ppm with date:=⟨year,1,1⟩},true,false,true,true,true,true,true,true,false,4500⟩
def utilityWorker : UtilityInformation := ⟨true,true,false,false,.employeeFurnishingUtility⟩

theorem license_and_records :
    (licenseCase false).tax=0 ∧ (licenseCase true).tax=30000 ∧
    utilityWorker.violation false=false ∧ utilityWorker.violation true=true := by decide +kernel
theorem electricity_expires_separate_fuel :
    (localPower 2026 450000).bill=some 4500 ∧ (localPower 2026 449999).bill=some 88500 ∧
    (localPower 2027 450000).bill=some 88500 := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
