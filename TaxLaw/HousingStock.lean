import TaxLaw.HomeLetting

namespace TaxLaw.Dwelling
open SourceReading Lean

/-- Determine status *after* removing government shares and
    apartments under (b)(4). Test each remaining right, including
    the cases in which advance approval is disregarded. -/
def qualifyingRight (soleStockRight priorPermission byOperationOfLaw
    holderNotIndividual originalSellerAcquiredFromCorpWithinYear : Bool) :=
  soleStockRight && (!priorPermission || byOperationOfLaw ||
    holderNotIndividual || originalSellerAcquiredFromCorpWithinYear)

structure Cooperative where
  classes : Nat
  everyStockholderHasDwellingRight : Bool
  onlyEarningsUntilLiquidation : Bool
  gross : Nat
  grossFromTenants : Nat
  minimumResidentialOrAncillaryBpsAllYear : Nat
  spent : Nat
  forTenantProperty : Nat
  deriving Repr, ToJson, FromJson

def tenantCorporation (c : Cooperative) :=
  c.classes == 1 && c.everyStockholderHasDwellingRight && c.onlyEarningsUntilLiquidation &&
    ((c.gross > 0 && 4*c.gross ≤ 5*c.grossFromTenants) ||
     (8000 ≤ c.minimumResidentialOrAncillaryBpsAllYear) ||
     (c.spent > 0 && 9*c.spent ≤ 10*c.forTenantProperty))

def tenant (c : Cooperative) (fullyPaidReasonableAmountAccepted : Bool) :=
  tenantCorporation c && fullyPaidReasonableAmountAccepted

def election (elect previous revoke consent : Bool) :=
  elect || (previous && !(revoke && consent))

def interestOnBuildings (buildingAcquiredConstructedAlteredRehabbedMaintained landAcquired : Bool) :=
  buildingAcquiredConstructedAlteredRehabbedMaintained || landAcquired

structure Stock where
  company : Cooperative
  paidUpAccepted : Bool
  shares : Nat
  outstandingIncludingTreasury : Nat
  taxes164BuildingAndLand : Nat
  interest163Eligible : Nat
  /-- Each line either has a cost-reflecting allocation to all
      separate units including common cost, or uses stock. -/
  electionInForce : Bool
  separateTax? : Option Nat
  separateInterest? : Option Nat
  paidOrAccruedNotOtherwiseDeductible : Nat
  paidTotal : Nat
  excessProperlyAllocableToCapital : Nat
  businessOrIncomeDepreciationOnLeaseStock : Nat
  priorDisallowedDepreciation : Nat
  basisAtCloseIncludingCapital : Nat
  distributionUnitForStock : Bool
  principalResidence121 : Bool
  timingUnderTRA1986Section631 : Bool
  exceptionByRegulation : Bool

def shareOf (shares includingTreasury item : Nat) (elected : Bool) (alternative : Option Nat) :=
  let pro := (item*shares+includingTreasury/2)/includingTreasury
  if elected then alternative.getD pro else pro

def percentage (x : Stock) (item : Nat) (alternative : Option Nat) :=
  shareOf x.shares x.outstandingIncludingTreasury item x.electionInForce alternative

structure Entitlement where
  taxPortion : Nat
  interestPortion : Nat
  jointCeilingBeforeOtherLimits : Nat
  cannotExpenseIncreaseBasis : Nat
  depreciation : Nat
  carryDepreciation : Nat
  dwellingExchangeNoRecognition : Bool
  deriving Repr, DecidableEq

def stockEffect (paidUp : Bool) (x : Stock) : Entitlement :=
  let tax := percentage x x.taxes164BuildingAndLand x.separateTax?
  let rate := percentage x x.interest163Eligible x.separateInterest?
  let stockBasis := min x.excessProperlyAllocableToCapital (x.paidTotal-(tax+rate))
  let dep := x.businessOrIncomeDepreciationOnLeaseStock+x.priorDisallowedDepreciation
  let claimed := min dep x.basisAtCloseIncludingCapital
  let noGain := x.distributionUnitForStock && x.principalResidence121 &&
    x.timingUnderTRA1986Section631 && !x.exceptionByRegulation
  if paidUp then
    ⟨tax,rate,min (tax+rate) x.paidOrAccruedNotOtherwiseDeductible,stockBasis,claimed,dep-claimed,noGain⟩
  else ⟨0,0,0,stockBasis,0,0,noGain⟩

def currentStock (x : Stock) :=
  tenantCorporation x.company && x.shares > 0 && x.shares ≤ x.outstandingIncludingTreasury &&
    x.paidOrAccruedNotOtherwiseDeductible ≤ x.paidTotal

def coOp :=
  checked currentStock (fun x => !x.paidUpAccepted)
    (stockEffect true) (stockEffect false) (fun x => stockEffect x.paidUpAccepted x)
    (by intro x _; cases h : x.paidUpAccepted <;> simp)

def housingStock : Article "US:216" := ⟨coOp⟩
def companyStock : Article "CA:24382" := ⟨coOp⟩

theorem depreciation_cap (x : Stock) :
    let e := stockEffect true x
    e.depreciation ≤ x.basisAtCloseIncludingCapital ∧
      e.depreciation+e.carryDepreciation = x.businessOrIncomeDepreciationOnLeaseStock+x.priorDisallowedDepreciation ∧
      e.dwellingExchangeNoRecognition = (stockEffect false x).dwellingExchangeNoRecognition := by
  simp [stockEffect] <;> omega

def residenceCompany (bps : Nat) : Cooperative := ⟨1,true,true,100,78,bps,100,87⟩

theorem independent_routes :
    tenantCorporation (residenceCompany 8000) = true ∧
    tenantCorporation (residenceCompany 7999) = false ∧
    tenantCorporation {residenceCompany 7999 with forTenantProperty := 90} = true ∧
    tenantCorporation {residenceCompany 7999 with grossFromTenants := 80} = true := by decide +kernel

end TaxLaw.Dwelling
