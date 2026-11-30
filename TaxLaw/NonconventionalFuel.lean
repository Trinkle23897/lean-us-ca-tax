import TaxLaw.IndustrialCertificates
import TaxLaw.BusinessCreditOrder

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open California (Date)

inductive OldFuelSource where
  | shaleOrTarOil | brineDevonianOrCoalGas | tightGas | biomassGas
  | coalSynthetic | nonpetroleumCoke | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure FuelHistory where
  source : OldFuelSource
  opening : Date
  sale : Date
  well : Bool
  domestic : Bool
  possession : Bool
  unrelatedOrConsolidatedExternalResale : Bool
  gasCategoryApproved : Bool
  interstate1977 : Bool
  wellAfterStatutoryDate : Bool
  pre1980MarketableGas : Bool
  bindingBefore1997 : Bool
  originalUseByTaxpayer : Bool
  previousExtendedWindowCredit : Bool
  steelInputAlreadyCredited : Bool
  qualifyingBtu : Nat
  taxpayerGrossSalesBps : Nat
  annualDaysAfterOpening : Nat
  deflatorBps : Nat
  wellheadPriceCents : Nat
  grants : Nat
  taxExemptProceeds : Nat
  subsidizedFinancing : Nat
  aggregateCapital : Nat
  investmentCredits : Nat
  prior49and50 : Nat
  priorInvestmentOffsets : Nat
  priorRecoveryCredits : Nat
  priorRecoveryOffsets : Nat
  previousUses : Nat
  datesHistoricalRatesAndAllocationConfirmed : Bool
  deriving Repr, ToJson, FromJson

def gasProperty (x : FuelHistory) :=
  x.source == .brineDevonianOrCoalGas || x.source == .tightGas
def acceptableSource (x : FuelHistory) :=
  x.source != .other && !x.pre1980MarketableGas &&
    (!gasProperty x || x.gasCategoryApproved) &&
    (x.source != .tightGas || x.interstate1977 || x.wellAfterStatutoryDate)
def extendedFuelPeriod (x : FuelHistory) :=
  !x.well && x.bindingBefore1997 && 19930101 ≤ x.opening.stamp && x.opening.stamp < 19980701 &&
    (x.source == .biomassGas || x.source == .coalSynthetic ||
      (x.source == .nonpetroleumCoke && x.originalUseByTaxpayer))
def modernCoke (x : FuelHistory) :=
  x.source == .nonpetroleumCoke && !x.well &&
   (x.opening.year < 1993 || (19980630 < x.opening.stamp && x.opening.year < 2010)) &&
   !x.previousExtendedWindowCredit && !x.steelInputAlreadyCredited && x.sale.year ≥ 2006
def ordinaryFuelSite (x : FuelHistory) := 1980 ≤ x.opening.year && x.opening.year ≤ 1992
def fuelPeriodEnd (x : FuelHistory) :=
  Production.historicalSales (modernCoke x) (extendedFuelPeriod x) x.opening.stamp
def energySupport (x : FuelHistory) := x.grants+x.taxExemptProceeds+x.subsidizedFinancing
def sourceKnown (x : FuelHistory) :=
  x.datesHistoricalRatesAndAllocationConfirmed && x.opening.valid && x.sale.valid &&
    x.opening.stamp ≤ x.sale.stamp && x.taxpayerGrossSalesBps ≤ 10000 &&
    0 < x.deflatorBps && energySupport x ≤ x.aggregateCapital &&
    (!modernCoke x || (0 < x.annualDaysAfterOpening && x.annualDaysAfterOpening ≤ 366 &&
      (x.sale.year != 2013 || x.deflatorBps == 11975)))
def fuelWindow (x : FuelHistory) :=
  sourceKnown x && acceptableSource x && (x.domestic || x.possession) &&
    x.unrelatedOrConsolidatedExternalResale &&
    (ordinaryFuelSite x || extendedFuelPeriod x || modernCoke x) &&
    x.sale.year ≤ 2013 && x.sale.stamp ≤ fuelPeriodEnd x

def boeUnit := 5800000
def acceptedBtu (x : FuelHistory) :=
  if modernCoke x then min x.qualifyingBtu (4000*x.annualDaysAfterOpening*boeUnit)
  else x.qualifyingBtu
def industrialIndex (x : FuelHistory) (cents : Nat) := DRD.ratio x.deflatorBps 10000 cents
def pricePerBoe (x : FuelHistory) :=
  if x.source == .tightGas then 300 else industrialIndex x 300
def oilPhaseWidth (x : FuelHistory) := industrialIndex x 600
def wellheadExcess (x : FuelHistory) := x.wellheadPriceCents - industrialIndex x 2350
def productionBeforeOffsets (x : FuelHistory) :=
  let basis := DRD.ratio (pricePerBoe x*x.taxpayerGrossSalesBps) (100*boeUnit*10000) (acceptedBtu x)
  let indexed := if modernCoke x then basis
    else DRD.ratio (oilPhaseWidth x - wellheadExcess x) (oilPhaseWidth x) basis
  indexed - DRD.ratio (energySupport x) x.aggregateCapital indexed
def unpaidEnergyOffset (x : FuelHistory) := x.investmentCredits-x.prior49and50-x.priorInvestmentOffsets
def unpaidRecoveryOffset (x : FuelHistory) := x.priorRecoveryCredits-x.priorRecoveryOffsets
def nonconventionalAmount (x : FuelHistory) :=
  if fuelWindow x then productionBeforeOffsets x - unpaidEnergyOffset x - unpaidRecoveryOffset x else 0

def remainingOldFuel (x : FuelHistory) : Option CreditLot :=
  if !fuelWindow x || x.sale.year < 2006 || x.previousUses > nonconventionalAmount x then none
  else some {component := .c45K,origin := x.sale.year,firstCarryYear := 2006,
             dollars := nonconventionalAmount x-x.previousUses}

theorem old_production_ended (x : FuelHistory) (late : x.sale.year > 2013) :
    nonconventionalAmount x = 0 := by simp [nonconventionalAmount,fuelWindow,Nat.not_le.mpr late]

def cokeCredit (day : Nat) : FuelHistory :=
  ⟨.nonpetroleumCoke,⟨2009,5,7⟩,⟨2013,5,day⟩, false,true,false,true,false,false,false,false,
    false,true,false,false,10000*boeUnit,5000,365,11975,10000,20000,0,0,100000,
    5000,1000,600,300,60,1000,true⟩

theorem coke_time_and_offsets :
    nonconventionalAmount (cokeCredit 7) = 10720 ∧ nonconventionalAmount (cokeCredit 8) = 0 ∧
    (remainingOldFuel (cokeCredit 7)).map CreditLot.dollars = some 9720 ∧
    nonconventionalAmount {(cokeCredit 7) with steelInputAlreadyCredited := true} = 0 := by decide +kernel
end TaxLaw.BusinessCreditsLaw
