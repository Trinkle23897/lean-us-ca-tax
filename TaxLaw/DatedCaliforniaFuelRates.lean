import TaxLaw.InterstateFuels
import TaxLaw.FranchiseRightsAdministration
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)
inductive ExciseLiquid where
  | diesel | motor | aviation
  deriving DecidableEq, Repr, ToJson, FromJson
inductive FuelEffect where
  | instruction (term : String)
  | review (question : String)
  | date (day : Date)
  | millsPerGallon (rate : Nat)
  | milliGallons (volume : Nat)
  | microDollars (amount : Nat)
  deriving DecidableEq, Repr, ToJson
structure FuelTableLine where
  stamp : Nat
  stateRate : Nat
  interstateAddition : Nat
  deriving DecidableEq, Repr

-- CDTFA historical tables in effective-date order, in thousandths of a dollar per gallon.
-- https://cdtfa.ca.gov/taxes-and-fees/special-taxes-and-fees-tax-rates/fuel-taxes.htm
def fuelRateTable : ExciseLiquid → List FuelTableLine
  | .diesel =>
    [⟨20260701,482,497⟩,⟨20250701,466,505⟩,⟨20240701,454,569⟩,⟨20231001,441,648⟩,
     ⟨20230701,441,452⟩,⟨20220701,410,443⟩,⟨20210701,389,338⟩,⟨20200701,385,410⟩,
     ⟨20190701,360,400⟩,⟨20180701,360,340⟩,⟨20171101,360,210⟩,⟨20170701,160,210⟩,
     ⟨20160701,160,240⟩,⟨20150701,130,320⟩,⟨20140701,110,337⟩,⟨20130701,100,353⟩,
     ⟨20130101,100,345⟩,⟨20120701,100,305⟩,⟨20120101,130,305⟩,⟨20110701,130,217⟩,
     ⟨20110101,180,217⟩,⟨20100101,180,193⟩,⟨20090101,180,257⟩,⟨20080101,180,186⟩,
     ⟨20070101,180,187⟩,⟨20060101,180,150⟩,⟨20050101,180,115⟩,⟨20040101,180,98⟩,
     ⟨20030101,180,83⟩,⟨20020101,180,102⟩,⟨20010101,180,91⟩,⟨20000101,180,70⟩,
     ⟨19990101,180,71⟩,⟨19980101,180,83⟩,⟨19950701,180,0⟩]
  | .motor =>
    [⟨20260701,634,0⟩,⟨20250701,612,0⟩,⟨20240701,596,0⟩,⟨20230701,579,0⟩,
     ⟨20220701,539,0⟩,⟨20210701,511,0⟩,⟨20200701,505,0⟩,⟨20190701,473,0⟩,
     ⟨20171101,417,0⟩,⟨20170701,297,0⟩,⟨20160701,278,0⟩,⟨20150701,300,0⟩,
     ⟨20140701,360,0⟩,⟨20130701,395,0⟩,⟨20120701,360,0⟩,⟨20110701,357,0⟩,
     ⟨20100701,353,0⟩,⟨20020101,180,0⟩]
  | .aviation =>
    [⟨20260701,197,0⟩,⟨20250701,190,0⟩,⟨20240701,186,0⟩,⟨20020101,180,0⟩]
def fuelRateOn (product : ExciseLiquid) (d : Date) : Option FuelTableLine := do
  guard (d.valid && d.stamp ≤ 20261231)
  (fuelRateTable product).find? (fun x => x.stamp ≤ d.stamp)
def standardFuelRate (product : ExciseLiquid) (d : Date) :=
  (fuelRateOn product d).map (·.stateRate)
def fuelTerm (yes : Bool) (s : String) : List (Norm FuelEffect) := [clause yes False (.instruction s)]
def fuelVolumeRow (yes : Bool) (label : String) (n : Nat) : List (Norm FuelEffect) :=
  fuelTerm yes label ++ [clause yes False (.milliGallons n)]
def fuelTaxRow (yes : Bool) (gallonsThousandths : Nat) (rate : Option Nat) : List (Norm FuelEffect) :=
  [clause (yes && rate.isSome) False (.millsPerGallon (rate.getD 0)),
   clause (yes && rate.isSome) False (.microDollars (gallonsThousandths*rate.getD 0)),
   clause (yes && rate.isNone) False (.review "Check the date and applicable rate for this fuel.")]
theorem fuel_tables_strictly_ordered :
    [ExciseLiquid.motor,.diesel,.aviation].all (fun k =>
      let table := fuelRateTable k
      (table.zip table.tail).all (fun pair => pair.1.stamp > pair.2.stamp)) := by decide +kernel
theorem fuel_boundary_rates :
    standardFuelRate .motor ⟨2025,6,30⟩ = FuelSale.rate false false ⟨2025,6,30⟩ ∧
    standardFuelRate .motor ⟨2025,7,1⟩ = some 612 ∧
    standardFuelRate .aviation ⟨2025,7,1⟩ = some 190 ∧
    standardFuelRate .diesel ⟨2025,7,1⟩ = FuelSale.rate true false ⟨2025,7,1⟩ ∧
    fuelRateOn .diesel ⟨2026,7,1⟩ = some ⟨20260701,482,497⟩ ∧
    fuelRateOn .diesel ⟨2027,1,1⟩ = none := by decide +kernel
end TaxLaw.StateProcedureLaw
