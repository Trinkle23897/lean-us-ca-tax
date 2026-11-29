import TaxLaw.DisallowedRental

namespace TaxLaw.Expense
open SourceReading

inductive Connection where
  | whollyExemptNoninterest | section212ForExemptInterest | carryExemptObligations
  | carrySharesDistributingExemptDividends | shortSalePayment | shortSaleUseOfCollateral
  | other
  deriving DecidableEq

structure Exemption where
  connection : Connection
  allocated : Nat
  homeInterestOrTaxesSolelyBecauseOfMilitaryOrParsonageAllowance : Bool
  postedCashEarningNoMaterialIncome : Bool

def spared (x : Exemption) := x.homeInterestOrTaxesSolelyBecauseOfMilitaryOrParsonageAllowance ||
  (x.connection == .shortSalePayment && x.postedCashEarningNoMaterialIncome)
def exemptRule := checked (fun e => e.connection != .other) spared Exemption.allocated
  (fun _ => 0) (fun e => if spared e then 0 else e.allocated) (fun _ _ => rfl)
def exemptEarnings : Article "US:265" := ⟨exemptRule⟩
def stateExempt : Article "CA:17280" := ⟨exemptRule⟩
def companyExempt : Article "CA:24425" := ⟨direct
  (fun excludedClassAndAllocation : Bool × Nat => excludedClassAndAllocation.1)
  (fun x => x.2)⟩

theorem housing_protected (x : Exemption)
    (a : x.homeInterestOrTaxesSolelyBecauseOfMilitaryOrParsonageAllowance = true) :
    spared x = true := by simp [spared,a]

structure Services where
  personIsEmployee : Bool
  greatestOwnershipBPWithModified318 : Nat
  servicesArePrincipalAndSubstantiallyByEmployeeOwners : Bool
  substantiallyAllForOneRelatedRecipientGroup : Bool
  purposeIsAvoidanceForEmployeeOwners : Bool
  neededToPreventAvoidanceOrClearlyReflectIncome : Bool

def reassign (x : Services) := x.personIsEmployee && x.greatestOwnershipBPWithModified318 > 1000 &&
  x.servicesArePrincipalAndSubstantiallyByEmployeeOwners &&
  x.substantiallyAllForOneRelatedRecipientGroup && x.purposeIsAvoidanceForEmployeeOwners &&
  x.neededToPreventAvoidanceOrClearlyReflectIncome

theorem ownership (x : Services) (h : x.greatestOwnershipBPWithModified318 ≤ 1000) :
    reassign x = false := by simp [reassign,Nat.not_lt.mpr h]

def personalServices : Article "US:269A" :=
  ⟨direct reassign (fun _ => "mayReallocateEmployeeOwnerAndCorporationForFederalIncomeTax")⟩
def stateServices : Article "CA:17287" :=
  ⟨direct reassign (fun _ => "mayReallocateEmployeeOwnerAndCorporationForCaliforniaPIT")⟩

structure Purchase where
  /-- Acquisitions in 2025. Liquidation plan adoption separately dated. -/
  newControlByVotingPowerOrValueBP : Nat
  unrelatedCorporateAssetWithCarryoverBasis : Bool
  avoidancePrincipalForAcquisition : Bool
  qualifyingStockPurchaseAndNo338Or24519Election : Bool
  liquidatedWithPlanAdoptedWithinTwoYears : Bool
  avoidancePrincipalForLiquidation : Bool
  advantageOtherwiseUnavailable : Bool

def purchase (x : Purchase) :=
  (x.newControlByVotingPowerOrValueBP ≥ 5000 || x.unrelatedCorporateAssetWithCarryoverBasis) &&
    x.avoidancePrincipalForAcquisition && x.advantageOtherwiseUnavailable

def windingUp (x : Purchase) := x.qualifyingStockPurchaseAndNo338Or24519Election &&
  x.liquidatedWithPlanAdoptedWithinTwoYears && x.avoidancePrincipalForLiquidation &&
  x.advantageOtherwiseUnavailable

inductive Power where
  | none | mayDeny | denySubjectToAgencyAdjustment
  deriving DecidableEq

def prohibition (s : Bool) (x : Purchase) :=
  if s && purchase x then Power.denySubjectToAgencyAdjustment
  else if purchase x || windingUp x then .mayDeny else .none

theorem power_differs (x : Purchase) (p : purchase x = true) :
    prohibition true x = .denySubjectToAgencyAdjustment ∧ prohibition false x = .mayDeny := by
  simp [prohibition,p]

def purchaseRule (s : Bool) := direct (fun _ => true)
  (fun x => (prohibition s x,purchase x || (!s && windingUp x)))
def usAcquisition : Article "US:269" := ⟨purchaseRule false⟩
def caAcquisition : Article "CA:24431" := ⟨purchaseRule true⟩

end TaxLaw.Expense
