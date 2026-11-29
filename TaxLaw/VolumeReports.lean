import TaxLaw.HealthFundShares
import TaxLaw.BeverageSurtax
namespace TaxLaw.StateTrade
open SourceReading Procedure Merchants Lean
def milliToHundredths (spirits : Bool) (ml : Nat) :=
 (ml*(if spirits then 264172 else 264170)+5000000)/10000000
theorem conversion_error (spirits : Bool) (ml : Nat) :
 let exact := ml*(if spirits then 264172 else 264170)
 let rounded := milliToHundredths spirits ml * 10000000
 rounded ≤ exact+5000000 ∧ exact < rounded+5000000 := by
 cases spirits <;> simp [milliToHundredths] <;> omega
structure Volume where
 category : DrinkTaxes.StateKind
 abvBps : Nat
 unitMilliliters : Nat
 count : Nat
 principalApplies : Bool
 surtaxApplies : Bool
 classificationAndAllExemptionsChecked : Bool
 deriving Repr,ToJson,FromJson
structure Report where
 hundredthsGallons : Nat
 incorrectPerUnitComparison : Nat
 ordinaryHundredthsCent : Nat
 surtaxHundredthsCent : Nat
 deriving Repr,ToJson,DecidableEq
def useLiters (x : Volume) : Except String Report := do
 if x.category==.beer || x.abvBps>10000 || !x.classificationAndAllExemptionsChecked then
  throw "Check statutory wine or distilled classification, alcohol and taxable events."
 let convert := milliToHundredths (x.category==.distilled)
 let n := convert (x.count*x.unitMilliliters)
 let s : DrinkTaxes.Sale := ⟨x.principalApplies,x.surtaxApplies,false,x.category,x.abvBps,n⟩
 return ⟨n,x.count*convert x.unitMilliliters,DrinkTaxes.ordinaryTax s,DrinkTaxes.extraTax s⟩
def exampleLiters (category : DrinkTaxes.StateKind) (bp : Nat) : Volume :=
 ⟨category,bp,750,12000,true,true,true⟩
def maySecure (estimatedCents : Nat) :=
 if 2*estimatedCents<50000 then none else some (50000,2*estimatedCents)
def volume_32452_1 : Article "CA:32452.1" :=
  ⟨onFacts useLiters⟩
def permit_32101 : Article "CA:32101" :=
  ⟨onFacts (fun enumeratedLicenseOrWineShipperPermitIssued : Bool => (enumeratedLicenseOrWineShipperPermitIssued,enumeratedLicenseOrWineShipperPermitIssued))⟩
def security_32102 : Article "CA:32102" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (subject,boardDeemsNecessary,specifiedTrustForm) := q
    (subject && boardDeemsNecessary,subject && boardDeemsNecessary && specifiedTrustForm))⟩
def range_32103 : Article "CA:32103" :=
  ⟨onFacts maySecure⟩
def withdraw_32104 : Article "CA:32104" :=
  ⟨onFacts Stamped.bondWithdrawal⟩
def delinquency_32106 : Article "CA:32106" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (certified,availableFromSecurity) := q
    min certified availableFromSecurity)⟩
def notifyABC_32107 : Article "CA:32107" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (bondInvalid,overdueTaxOrPenalty) := q
    bondInvalid || overdueTaxOrPenalty)⟩
def carrier_32109 : Article "CA:32109" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (intoCaCommonCarrier,railroadOrSteamship,issued,revoked) := q
    (intoCaCommonCarrier && !railroadOrSteamship,issued && !revoked))⟩
def beerWine_32110 : Article "CA:32110" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (manufacturerOrProducerShipment23661_5,issued,revoked) := q
    (manufacturerOrProducerShipment23661_5,issued && !revoked))⟩
def spirits_32111 : Article "CA:32111" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (distilledManufacturerShipment23661,issued,revoked) := q
    (distilledManufacturerShipment23661,issued && !revoked))⟩
def coordinate_32152 : Article "CA:32152" :=
  ⟨CivicProperty.institution "Board must coordinate beer and wine taxation with federal taxation to the extent permitted."⟩
def verify_32203 : Article "CA:32203" :=
  ⟨CivicProperty.institution "Board must check common carrier and on-board distilled sales reports for accuracy."⟩
def surtaxFund_32230 : Article "CA:32230" :=
  ⟨onFacts (fun q : Nat × Nat × Nat =>
    let (surtax,interest,penalties) := q
    (surtax+interest+penalties,"General Fund"))⟩
def primaryFund_32501 : Article "CA:32501" :=
  ⟨onFacts (fun q : Nat × Nat × Nat =>
    let (tax,interest,penalties) := q
    (tax+interest+penalties,"Alcohol Beverage Control Fund"))⟩
def transfer_32502 : Article "CA:32502" :=
  ⟨onFacts (fun q : Bool × Nat × Nat =>
    let (controllerOrder,amount,refunds) := q
    if controllerOrder then some (min refunds amount,amount-refunds) else none)⟩
end TaxLaw.StateTrade
