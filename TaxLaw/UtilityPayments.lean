import TaxLaw.RecoveryGrants

namespace TaxLaw.Recovery
open SourceReading Lean

inductive Conservation
  | ruralCleanWater | ruralAbandonedMine | waterBank | emergency | agricultural
  | resourceDevelopment | watershedDeemedSimilar | statePaymentsToIndividuals | other
  deriving DecidableEq
structure Land where
  program : Conservation
  payment : Nat
  portionMeetingBothDepartmentDeterminations : Nat
  assignedToAllowedCurrentDeduction : Nat
  electionTimelyIncludingExtensions : Bool
  electedOut : Nat

def portion (p : Land) :=
  min p.payment p.portionMeetingBothDepartmentDeterminations -
    p.assignedToAllowedCurrentDeduction - (if p.electionTimelyIncludingExtensions then p.electedOut else 0)

structure TaxEffect where
  excluded : Nat
  preventsDeduction : Nat
  preventsCredit : Nat
  omitBasisIncrease : Nat
  reduceBasis : Nat
  deriving DecidableEq

def conservation : Article "US:126" :=
  ⟨direct (fun p => p.program != .other) (fun p => TaxEffect.mk (portion p) (portion p) (portion p) (portion p) 0)⟩

theorem opt_out (p : Land) (timely : p.electionTimelyIncludingExtensions = true)
    (whole : p.electedOut ≥ p.payment) : portion p = 0 := by simp [portion,timely]; omega

inductive Forest where
  | stateForestryImprovement | usStewardship | incentives | other
  deriving DecidableEq
def trees := direct (fun x : Bool × Forest × Nat => x.1 && x.2.1 != .other)
  (fun x => TaxEffect.mk x.2.2 x.2.2 0 x.2.2 0)
def forestIndividual : Article "CA:17135.5" := ⟨trees⟩
def forestCompany : Article "CA:24308.5" := ⟨trees⟩

def boundaryWaters := direct (fun x : Nat × Bool => x.1 ≥ 1985) (fun x => !x.2) -- except §1078(f)(2)
def restriction : Article "CA:17136" := ⟨boundaryWaters⟩
def companyRestriction : Article "CA:24308" := ⟨boundaryWaters⟩

structure Customer where
  sellerOfPowerOrGasToPurchaserOrIndirect : Bool
  dwellingInstallReducesUseOrImprovesDemand : Bool
  qualifyingFacility210PURPA : Bool
  amount : Nat

def energyRelief (c : Customer) :=
  if c.qualifyingFacility210PURPA then 0 else c.amount

def energy : Article "US:136" :=
  ⟨direct (fun c => c.sellerOfPowerOrGasToPurchaserOrIndirect && c.dwellingInstallReducesUseOrImprovesDemand)
    (fun c => TaxEffect.mk (energyRelief c) (energyRelief c) (energyRelief c) 0 (energyRelief c))⟩

-- Energy property grants reduce basis as specified by §50(c) and
-- Treasury §1603(f) adjustments. The second component is AMTI.
structure EnergyGrant where
  treasury1603SpecifiedPropertyPlacedInService : Bool
  dollars : Nat
  basisAdjustment50cAnd1603f : Nat
def treasury := direct EnergyGrant.treasury1603SpecifiedPropertyPlacedInService
  (fun x => (x.dollars,x.dollars,x.basisAdjustment50cAnd1603f))
def recoveryAct : Article "CA:17131.3" := ⟨treasury⟩
def corporateRecoveryAct : Article "CA:24303" := ⟨treasury⟩

inductive Device
  | closet (ansi : Bool) (thousandthsOfGallon : Nat)
  | urinal (ansi : Bool) (thousandthsOfGallon : Nat)
  | washer (approved104and95 : Bool)
  | recycleWaterNecessary13553Or13554
  | solar25600 | thermal25600 | electricWind | guidebookElectricFuelCell | other
  deriving Repr, FromJson, ToJson

def waterDevice : Device → Bool
  | .closet a n => a && n ≤ 1600
  | .urinal a n => a && n ≤ 1000
  | .washer ok => ok
  | .recycleWaterNecessary13553Or13554 => true
  | _ => false

def powerDevice : Device → Bool
  | .solar25600 | .thermal25600 | .electricWind | .guidebookElectricFuelCell => true
  | _ => false

structure Rebate where
  localWaterOrEnergyAgencyOrSupplierRebate : Bool
  cecPUCOrSpecifiedPublicUtility : Bool
  incurredPurchaseOrInstall : Bool
  device : Device
  dollars : Nat
  deriving Repr, FromJson, ToJson

def refund (r : Rebate) :=
  r.localWaterOrEnergyAgencyOrSupplierRebate && r.incurredPurchaseOrInstall && waterDevice r.device

def exempt (r : Rebate) :=
  r.cecPUCOrSpecifiedPublicUtility && r.incurredPurchaseOrInstall && powerDevice r.device

def water : Article "CA:17138" := ⟨direct refund (fun r => ("agency price adjustment",r.dollars))⟩
def systemRebate : Article "CA:17138.1" := ⟨direct exempt Rebate.dollars⟩
def systemRebateCompany : Article "CA:24308.1" := ⟨direct exempt Rebate.dollars⟩

theorem separate_effects (x : Rebate) (h : refund x = true) : exempt x = false := by
  cases t : x.device <;> simp_all [refund,exempt,waterDevice,powerDevice]

structure Structure where
  began : Date
  residentialMitigationOrEarthquakeAuthority : Bool
  mitigationExpensesOrObligationsOfOwnerOrOccupant : Bool
  insurance10087a : Bool
  units : Nat
  amount : Nat

def earthquake (x : Structure) :=
  x.began.stamp ≥ 20150701 && x.residentialMitigationOrEarthquakeAuthority &&
    x.mitigationExpensesOrObligationsOfOwnerOrOccupant &&
    (x.insurance10087a || (2 ≤ x.units && x.units ≤ 10))

def hazard : Article "CA:17138.3" := ⟨direct earthquake Structure.amount⟩
def companyHazard : Article "CA:24308.7" := ⟨direct earthquake Structure.amount⟩

theorem large_complex (x : Structure) (large : x.units > 10) (no : x.insurance10087a = false) :
    earthquake x = false := by simp [earthquake,no,Nat.not_le.mpr large]

end TaxLaw.Recovery
