import California.Year

/-! Calendar 2025 CDTFA special tax and fee schedule. All outputs are cents
    except explicitly named whole-dollar amounts. Inputs are already taxable
    quantities after exemptions, refunds, duplicate-payment and situs tests. -/
namespace California.Excise
open Lean

/-- Quantity in thousandths of a taxable unit, rate in 1/10,000 dollar
    per unit, result rounded once to the nearest cent. -/
def perUnit (quantityMills rate : Nat) :=
  (quantityMills*rate + 50000) / 100000

inductive Fuel where
  | gasoline | diesel | aviationGasoline | jet | otherUse | alcohol
  | lpg | dmeBlend | dme | cngEquivalent | lngEquivalent | iftaDiesel
  deriving ToJson, FromJson, Repr

/-- CNG and LNG are expressed in the published equivalent units. IFTA
    diesel is the combined rate, never added again to ordinary diesel. -/
-- RTC 7360 7392 8651 8651.4 8651.5 8651.6 8651.8 8651.9 9405 60050
def fuelRate (kind : Fuel) (afterJuly1 : Bool) : Nat :=
  match kind with
  | .gasoline => if afterJuly1 then 6120 else 5960
  | .diesel => if afterJuly1 then 4660 else 4540
  | .aviationGasoline => if afterJuly1 then 1900 else 1860
  | .jet => 200
  | .otherUse => 1800
  | .alcohol => 900
  | .lpg | .dmeBlend | .dme => 600
  | .cngEquivalent => 887
  | .lngEquivalent => 1017
  | .iftaDiesel => if afterJuly1 then 9710 else 10230

-- RTC 8651.7
def flatFuelDollars (passenger : Bool) (pounds : Nat) :=
  if passenger || pounds ≤ 4000 then 36 else if pounds ≤ 8000 then 72 else
  if pounds ≤ 12000 then 120 else 168

/-- Only where a local fuel levy in whole cent increments has been adopted.
    Supply thousandths of a gallon or of the statutory unit for CNG. -/
-- RTC 9501
def localFuel (taxableMills levyCents : Nat) := (taxableMills*levyCents+500) / 1000

inductive Beverage where
  | beer | stillWine | sparklingCider | sparklingWine | spiritUpTo100 | spiritOver100
  deriving ToJson, FromJson, Repr

-- RTC 32151 32201 32220
def alcoholRate : Beverage → Nat
  | .beer | .stillWine | .sparklingCider => 2000
  | .sparklingWine => 3000
  | .spiritUpTo100 => 33000
  | .spiritOver100 => 66000

-- RTC 30101 30123 30130.51 30131.2
def cigarettes (count : Nat) := (count * (60 + 125 + 1000 + 250) + 50) / 100

-- RTC 30123 30130.51 30131.2
def tobacco (wholesaleCents : Nat) (afterJuly1 : Bool) :=
  ppm wholesaleCents (if afterJuly1 then 542700 else 529200)

-- RTC 31002
def nicotineRetail (priceCents : Nat) := ppm priceCents 125000

-- RTC 34011.2
def cannabisRate (d : Date) := if d.quarter = 3 then 190000 else 150000

/-- Aggregate receipts for the specified quarter and taxable subset are
    independently determined. This is solely a tax computation. -/
-- RTC 36011 36021
def quarterExcise (grossCents taxableCents : Nat) : Option Nat :=
  if taxableCents > grossCents then none else
  some (if grossCents < 500000 then 0 else ppm taxableCents 110000)

-- RTC 38115 38202
def timber (taxableHarvestValueCents : Nat) := ppm taxableHarvestValueCents 29000

-- RTC 40016
def electricity (taxableKWh : Nat) := perUnit (taxableKWh*1000) 3

-- RTC 41020 41030
def phone911and988 (lineMonthsOrPrepaidSales : Nat) :=
  (41*lineMonthsOrPrepaidSales, 8*lineMonthsOrPrepaidSales)

-- RTC 42102
def prepaidLocal (eligibleCents localPPM : Nat) := ppm eligibleCents localPPM

/-- Whole metric tons of lithium carbonate equivalent. Use the change in
    cumulative liability at *2025* rates so that only this batch is taxed. -/
-- RTC 47010
def lifetimeDollars (tons : Nat) :=
  413 * min 20000 tons + 620 * min 10000 (tons-20000) + 826 * (tons-30000)

def lithium (prior added : Nat) := 100 * (lifetimeDollars (prior+added) - lifetimeDollars prior)

theorem lifetime_monotone {x y : Nat} (h : x ≤ y) : lifetimeDollars x ≤ lifetimeDollars y := by
  have h1 : min 20000 x ≤ min 20000 y := by omega
  have h2 : min 10000 (x - 20000) ≤ min 10000 (y - 20000) := by omega
  unfold lifetimeDollars; omega

theorem lithium_batch (n a b : Nat) :
    lithium n (a+b) = lithium n a + lithium (n+a) b := by
  have h := lifetime_monotone (show n ≤ n+a by omega)
  have k := lifetime_monotone (show n+a ≤ (n+a)+b by omega)
  unfold lithium; rw [← Nat.add_assoc]; omega

/-- Split net revenue. Further county allocations have separate conditions. -/
-- RTC 47100
def lithiumSplit (netCents : Nat) :=
  let counties := ppm netCents 800000
  (counties, netCents-counties)

-- RTC 44002 44003
def marineInvasive (qualifyingArrivals : Nat) := qualifyingArrivals * 100000

-- RTC 45151
def landfill (taxableMilliTons : Nat) := perUnit taxableMilliTons 14000

-- RTC 46051
def oilPrevention (milliBarrels : Nat) (afterJuly1 : Bool) :=
  perUnit milliBarrels (if afterJuly1 then 960 else 940)

-- RTC 50108 50109
def undergroundStorage (taxableMilliGallons : Nat) := perUnit taxableMilliGallons 200

/-- HSC §§25205.5/25205.6 and implementing fee schedules. A 2025 generation
    period is reported in fiscal year 2026–27. Counts are after exclusions. -/
-- RTC 43053
def generationHandling (milliTons : Nat) :=
  if milliTons < 5000 then 0 else 6224 * ((milliTons+999)/1000)

-- RTC 43054
def environmentalDollars (qualifyingEmployees : Nat) :=
  if qualifyingEmployees < 100 then 0 else if qualifyingEmployees < 250 then 1235
  else if qualifyingEmployees < 500 then 2651 else if qualifyingEmployees < 1000 then 15674
  else 52997

/-- An amount at one specified tax point. Combination with any additional
    retail, licensing or local tax is separately determined. -/
inductive Basis where
  | motorFuel (kind : Fuel) (milliUnits : Nat)
  | beverage (kind : Beverage) (milliWineGallons : Nat)
  | cigarettes (count : Nat)
  | tobacco (wholesaleCents : Nat)
  | nicotineRetail (priceCents : Nat)
  | cannabis (taxableGrossCents : Nat)
  | quarterly36011 (gross taxable : Nat)
  | timber (valueCents : Nat)
  | phone (units : Nat)
  | electricity (kWh : Nat)
  | lithium (prior added : Nat)
  | marine (arrivals : Nat)
  | landfill (milliTons : Nat)
  | oil (milliBarrels : Nat)
  | undergroundStorage (milliGallons : Nat)
  | wasteGenerated (milliTons : Nat)
  | environmental (employees : Nat)
  deriving ToJson, FromJson, Repr

def taxCents (d : Date) (base : Basis) : Option Nat :=
  if !d.valid2025 then none else
  let second := decide (d.month ≥ 7)
  match base with
  | .motorFuel k n => some (perUnit n (fuelRate k second))
  | .beverage k n => some (perUnit n (alcoholRate k))
  | .cigarettes n => some (cigarettes n)
  | .tobacco n => some (tobacco n second)
  | .nicotineRetail n => some (nicotineRetail n)
  | .cannabis n => some (ppm n (cannabisRate d))
  | .quarterly36011 a b => quarterExcise a b
  | .timber n => some (timber n)
  | .phone n => some ((phone911and988 n).1+(phone911and988 n).2)
  | .electricity n => some (electricity n)
  | .lithium n a => some (lithium n a)
  | .marine n => some (marineInvasive n)
  | .landfill n => some (landfill n)
  | .oil n => some (oilPrevention n second)
  | .undergroundStorage n => some (undergroundStorage n)
  | .wasteGenerated n => some (generationHandling n)
  | .environmental n => some (100*environmentalDollars n)

theorem quarterly_switches :
    taxCents ⟨2025,6,30⟩ (.cannabis 10000) = some 1500 ∧
    taxCents ⟨2025,7,1⟩ (.cannabis 10000) = some 1900 ∧
    taxCents ⟨2025,9,30⟩ (.cannabis 10000) = some 1900 ∧
    taxCents ⟨2025,10,1⟩ (.cannabis 10000) = some 1500 ∧
    taxCents ⟨2025,9,31⟩ (.cannabis 10000) = none := by decide +kernel

theorem units :
    taxCents ⟨2025,7,1⟩ (.motorFuel .gasoline 100000) = some 6120 ∧
    taxCents ⟨2025,6,30⟩ (.motorFuel .diesel 100000) = some 4540 ∧
    cigarettes 20 = 287 ∧ lithium 19999 2 = 103300 ∧
    generationHandling 4999 = 0 ∧ generationHandling 5001 = 37344 := by decide +kernel

end California.Excise
