import TaxLaw.ResearchCosts

namespace TaxLaw.Improvement
open Lean SourceReading

structure Timber where
  qualifiedCommercialTimberUS : Bool
  inCalifornia : Bool
  netOfUntaxedReimbursements : Nat
  trust : Bool
  marriedSeparate : Bool
  expensesElected : Bool
  amortizationElected : Bool
  allocationUsedByOthers : Nat

def forestNow (t : Timber) :=
  let limit := if t.trust then 0 else if t.marriedSeparate then 5000 else 10000
  if t.expensesElected then min t.netOfUntaxedReimbursements (limit-t.allocationUsedByOthers) else 0

/-- Both elections are per qualified parcel. First 6 months in a
    full calendar tax year, so 6/84 of the unexpensed amount. -/
def forestAmount (t : Timber) :=
  let d := forestNow t
  let next := t.netOfUntaxedReimbursements-d
  let m := if t.amortizationElected then Research.recognized next 84 6 else 0
  (d+m,next-m)

theorem trust_no_expense (t : Timber) (h : t.trust = true) : forestNow t = 0 := by
  simp [forestNow,h]

def timberRule (s : Bool) := direct (fun t => t.qualifiedCommercialTimberUS &&
  (!s || t.inCalifornia)) forestAmount
def timber : Article "US:194" := ⟨timberRule false⟩
def localForest : Article "CA:17278.5" := ⟨timberRule true⟩
def corporateForest : Article "CA:24372.5" := ⟨timberRule true⟩

structure Inject where
  amount : Nat
  injectedByQualifiedTertiaryMethodThisYear : Bool
  recoverableHydrocarbon : Bool
  otherDeductionOr263cElection : Bool

def inject : Article "US:193" := ⟨direct (fun x : Inject =>
  x.injectedByQualifiedTertiaryMethodThisYear && !x.recoverableHydrocarbon &&
  !x.otherDeductionOr263cElection) Inject.amount⟩

inductive Oil where
  | injectant193 (depreciation : Nat)
  | intangibleOilGas (costYear : Nat)
def costs : Article "CA:17260" := ⟨direct (fun z : Oil => match z with
  | .injectant193 _ => true | .intangibleOilGas y => y ≥ 2024)
  (fun z => match z with | .injectant193 d => d | .intangibleOilGas _ => 0)⟩

structure Cleanup where
  year : Nat
  qualifiedSitePollutantAndCertificate : Bool
  federalElection : Bool
  qualifiedCost : Nat

def cleanup (state : Bool) (x : Cleanup) :=
  if x.qualifiedSitePollutantAndCertificate && x.federalElection &&
    x.year ≤ (if state then 2003 else 2011) then x.qualifiedCost else 0

theorem expired (x : Cleanup) (y : 2012 ≤ x.year) (s : Bool) :
    cleanup s x = 0 := by
  have us : ¬x.year ≤ 2011 := by omega
  have ca : ¬x.year ≤ 2003 := by omega
  cases s <;> simp [cleanup,us,ca]

def recoveryRule (s : Bool) := direct (fun x : Cleanup => x.year ≥ 1998) (cleanup s)
def cleanupSites : Article "US:198" := ⟨recoveryRule false⟩
def localSites : Article "CA:17279.4" := ⟨recoveryRule true⟩
def companySites : Article "CA:24369.4" := ⟨recoveryRule true⟩
def disaster : Article "CA:17279.6" :=
  ⟨direct (fun paidUnder198A : Nat => paidUnder198A > 0) (fun _ => 0)⟩

structure Control where
  electedAndNewCertifiedAirOrWaterFacility : Bool
  inCalifornia : Bool
  connectedPlantOperatingYear : Nat
  airCoalAndInServiceAfterApril112005 : Bool
  netAmortizableBasis : Nat
  elapsedFromProperStart : Nat

def term (x : Control) := if x.connectedPlantOperatingYear < 1976 then 60
  else if x.airCoalAndInServiceAfterApril112005 then 84 else 0

def pollutionRule (state : Bool) := direct (fun x : Control =>
  x.electedAndNewCertifiedAirOrWaterFacility && (!state || x.inCalifornia) && term x > 0)
  (fun x => Research.recognized x.netAmortizableBasis (term x) x.elapsedFromProperStart)
def facility : Article "US:169" := ⟨pollutionRule false⟩
def stateFacility : Article "CA:24372.3" := ⟨pollutionRule true⟩

structure Fertilizer where
  businessOfFarming : Bool
  taxpayerOrTenantUsedInFarmingBeforeOrWhenIncurred : Bool
  elected : Bool
  qualifyingMaterialAndApplicationCost : Nat

def tillage : Article "US:180" := ⟨direct (fun x : Fertilizer => x.businessOfFarming &&
  x.taxpayerOrTenantUsedInFarmingBeforeOrWhenIncurred && x.elected) Fertilizer.qualifyingMaterialAndApplicationCost⟩
def stateTillage : Article "CA:24377" := ⟨tillage.rule⟩

structure Farming where
  farmBusinessElectionAndQualifiedPlan : Bool
  netConservationExpense : Nat
  ordinaryCarry : Nat
  grossFarmingIncome : Nat

def soil (f : Farming) :=
  let amount := f.netConservationExpense+f.ordinaryCarry
  let d := min amount (f.grossFarmingIncome/4)
  (d,amount-d)

theorem soil_cap (f : Farming) : (soil f).1*4 ≤ f.grossFarmingIncome ∧
    (soil f).1+(soil f).2 = f.netConservationExpense+f.ordinaryCarry := by
  simp only [soil]; omega

def conserve : Article "US:175" := ⟨direct Farming.farmBusinessElectionAndQualifiedPlan soil⟩

structure Barrier where
  qualifyingRemovalAndElected : Bool
  amountOwnedOrLeasedNetOfCredit : Nat
  completionYear : Nat
  costYear : Nat

def barrierRule (s : Bool) := direct Barrier.qualifyingRemovalAndElected (fun b =>
  (if s then b.completionYear else b.costYear,min 15000 b.amountOwnedOrLeasedNetOfCredit,
    b.amountOwnedOrLeasedNetOfCredit-15000))
def accessible : Article "US:190" := ⟨barrierRule false⟩
def stateAccessible : Article "CA:24383" := ⟨barrierRule true⟩

structure Fund where
  employer501c22AndERISA4223 : Bool
  amount : Nat
  totalPeriod : Nat
  before : Nat
  during : Nat

def withdrawal : Article "US:194A" := ⟨direct
  (fun x : Fund => x.employer501c22AndERISA4223 && x.totalPeriod > 0 &&
    x.before+x.during ≤ x.totalPeriod)
  (fun x => Research.recognized x.amount x.totalPeriod (x.before+x.during) -
    Research.recognized x.amount x.totalPeriod x.before)⟩

end TaxLaw.Improvement
