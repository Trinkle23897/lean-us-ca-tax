import TaxLaw.CollectionPeriod
import TaxLaw.Diesel
namespace TaxLaw.FuelSale
open SourceReading Procedure Merchants Lean
open California
abbrev published := ExciseReimbursement.fuelRate25
def reduction (diesel federalCut allocationCut : Bool) (us previousCombined : Nat) : Option Nat :=
 if !federalCut || !allocationCut || us ≥ (if diesel then 150 else 90) then none
 else some ((if diesel then previousCombined else 270)-us)
theorem recomputed_gas (us prior : Nat) (h : us<90) :
 reduction false true true us prior = some (270-us) ∧ (270-us)+us=270 := by
 simp [reduction,Nat.not_le_of_gt h]; omega
def rate (diesel aviation : Bool) (day : Date) : Option Nat :=
 if !day.valid2025 || diesel && aviation then none
 else if aviation then some (if day.month<7 then 186 else 190)
 else some (published diesel (day.month≥7))
structure Fill where
 exciseDay : Date
 saleDay : Date
 ordinaryBothFullyTaxedNoExemption : Bool
 location : Sales.Location
 diesel : Bool
 gallons : Nat
 exclusivePricePerGallonMills : Nat
 deriving Repr,ToJson,FromJson
structure Receipt where
 pretaxMills : Nat
 federalMills : Nat
 stateExciseMills : Nat
 salesBaseMills : Nat
 retailRatePPM : Nat
 retailTaxCents : Nat
 taxIncludedCents : Nat
 deriving Repr,ToJson,DecidableEq
def federalRates (day : Date) (diesel : Bool) :=
 SpecialExcise.amountPerGallon ⟨day, if diesel then .diesel else .ordinaryGas,true,1,false,false,false,false⟩
def salesBase (diesel : Bool) (retail federal ca : Nat) :=
 retail + federal + (if diesel then 0 else ca)
theorem diesel_excludes_state (p f a b : Nat) :
 salesBase true p f a = salesBase true p f b := by rfl
theorem fuel_bases_differ (p f a : Nat) :
 salesBase false p f a = salesBase true p f a + a := by simp [salesBase]
def receipt (x : Fill) (district caRate : Nat) : Receipt :=
 let p := x.gallons*x.exclusivePricePerGallonMills
 let f := federalRates x.exciseDay x.diesel
 let federal := x.gallons*(f.1+f.2)
 let ca := x.gallons*caRate
 let base := salesBase x.diesel p federal ca
 let taxRate := (if x.diesel then Sales.statewide + SalesAct.dieselRate x.saleDay else 22500)+district
 let tax := (base * taxRate + 5000000)/10000000
 ⟨p,federal,ca,base,taxRate,tax,(p+federal+ca+5)/10+tax⟩
theorem diesel_adjustment_does_not_increase_retail (x : Fill) (district a b : Nat) (hd : x.diesel) :
 (receipt x district a).retailTaxCents = (receipt x district b).retailTaxCents := by
 simp [receipt,salesBase,hd]
def sale (x : Fill) : Except String Receipt := do
 let some s := Sales.locationRate x.saleDay x.location | throw "Confirm situs and 2025 district rate."
 let some c := rate x.diesel false x.exciseDay | throw "Only published 2025 rates."
 if !x.ordinaryBothFullyTaxedNoExemption || x.exciseDay.stamp>x.saleDay.stamp then
   throw "Verify removal and retail sale. One fully taxed ordinary fuel lot, exclusive price, no excise refunds or special uses."
 return receipt x (s-Sales.statewide) c
def retail (diesel summer : Bool) : Fill :=
 let d : Date := if summer then ⟨2025,7,1⟩ else ⟨2025,6,30⟩
 ⟨d,d,true,.verifiedAllIn Sales.statewide,diesel,100,3000⟩
def motor : Article "CA:7360" :=
  ⟨onFacts (fun q : Bool × Date × Nat =>
    let (aviation,day,taxableGallons) := q
    (rate false aviation day).map (· * taxableGallons))⟩
def diesel : Article "CA:60050" :=
  ⟨onFacts (fun q : Date × Nat =>
    let (day,taxableGallons) := q
    (rate true false day).map (· * taxableGallons))⟩
end TaxLaw.FuelSale
