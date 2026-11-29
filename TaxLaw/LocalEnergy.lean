import TaxLaw.GroceryAssessments
namespace TaxLaw.Levy
open SourceReading Procedure Merchants Lean
def countyLicense : Article "CA:7284" :=
  ⟨direct (fun lawfulUnincorporatedMulti : Bool × Bool => lawfulUnincorporatedMulti.1)
    (fun x => ("May tax for revenue or regulation",if x.2 then "Measure must fairly reflect in-jurisdiction share" else ""))⟩
structure Organization where
  programServiceCostFee : Bool
  incomeGrossOrFlat : Bool
  specifiedClergyOfReligiousOrganizationGranted501c3 : Bool
  exempt23701d : Bool
  described501c3Nonprofit : Bool
def shielded (x : Organization) :=
  !x.programServiceCostFee && ((x.incomeGrossOrFlat && x.specifiedClergyOfReligiousOrganizationGranted501c3) ||
     (x.exempt23701d && x.described501c3Nonprofit))
def noLicense : Article "CA:7284.1" := ⟨onFacts shielded⟩
inductive Utility where
  | electricity | gas | water | sewer | telephone | telegraph | cableTV | other
  deriving DecidableEq, Repr, FromJson, ToJson
def countyUtility : Article "CA:7284.2" :=
  ⟨onFacts (fun unincorporatedAndSource : Bool × Utility =>
     unincorporatedAndSource.1 && unincorporatedAndSource.2 != .other)⟩
def localPoll : Article "CA:7284.4" :=
  ⟨onFacts (fun voteRequiredAndPassed : Bool × Bool => !voteRequiredAndPassed.1 || voteRequiredAndPassed.2)⟩
structure Energy where
  source : Utility
  otherwiseSubjectAndRequirementsChecked : Bool
  date : Date
  consumptionBaseCents : Nat
  localRatePPM : Nat
  localAgencyOrSpecifiedTransit : Bool
  separatelyMeteredAndDedicated : Bool
  cngCompressorMotorFuelOwnUseOrElectricPublicTransitBusCharging : Bool
  customerPremisesProductionSolelyForCustomerOrTenants : Bool
  qualifyingRenewableFacility : Bool
  emissionsPerformanceSizingFuelAndParallelGridRequirements : Bool
  totalElectricalEfficiencyPPM : Nat
  paysAnyApplicableNonrenewableFuelUtilityTax : Bool
  deriving Repr, ToJson, FromJson
def busExemption (x : Energy) := x.localAgencyOrSpecifiedTransit && x.separatelyMeteredAndDedicated &&
  (x.source == .gas || x.source == .electricity) &&
   x.cngCompressorMotorFuelOwnUseOrElectricPublicTransitBusCharging
def efficient (x : Energy) := x.emissionsPerformanceSizingFuelAndParallelGridRequirements &&
  x.totalElectricalEfficiencyPPM ≥ 450000 && x.paysAnyApplicableNonrenewableFuelUtilityTax
def selfExemption (x : Energy) := x.date.year < 2027 && x.source == .electricity &&
  x.customerPremisesProductionSolelyForCustomerOrTenants && (x.qualifyingRenewableFacility || efficient x)
def vehicles : Article "CA:7284.3" := ⟨onFacts busExemption⟩
def ownEnergy : Article "CA:7284.5" := ⟨onFacts selfExemption⟩
theorem energy_ends (x : Energy) (expired : x.date.year ≥ 2027) : selfExemption x = false := by
  simp [selfExemption,Nat.not_lt.mpr expired]
structure UtilityDue where
  exemptDedicatedMeter : Bool
  exemptOwnElectricity : Bool
  dollarsInCents : Nat
  deriving Repr, DecidableEq, ToJson
def powerBill (x : Energy) : Except String UtilityDue := do
  let a := busExemption x
  let b := selfExemption x
  let scaled := if a || b then 0 else x.consumptionBaseCents*x.localRatePPM
  if !x.date.valid2025 || x.source == .other || x.totalElectricalEfficiencyPPM > 1000000 ||
      !x.otherwiseSubjectAndRequirementsChecked || scaled%1000000 != 0 then
    throw "Verify local rates, classified supply/use, efficiency and underlying fuel separately. Exact cents only."
  return ⟨a,b,scaled/1000000⟩
def generator (efficiency : Nat) : Energy :=
  ⟨.electricity,true,⟨2025,8,15⟩,1200000,70000,false,false,false,true,false,true,efficiency,true⟩
inductive Disclosure where
  | authorizedLocalTaxStaff | employeeFurnishingUtility | customerTaxCalculation
  | courtProtectedCollection | reciprocalLocalCalculation | grossPublicOwned
  | energySurchargeAgency | gc7927410 | gc7925000 | other
def barred (audit : Bool) : Disclosure → Bool
  | .employeeFurnishingUtility => audit
  | .gc7925000 => !audit
  | .other => true
  | _ => false
def misdemeanor (audit : Bool) :=
  direct (barred audit) (fun _ => ("Misdemeanor. Court may impose fine or county imprisonment or both.",1000,12))
def permitReturn : Article "CA:7284.6" := ⟨misdemeanor false⟩
def permitAudit : Article "CA:7284.7" := ⟨misdemeanor true⟩
end TaxLaw.Levy
