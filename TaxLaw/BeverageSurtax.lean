import TaxLaw.AlcoholTariffs
namespace TaxLaw.DrinkTaxes
open SourceReading Procedure Merchants Lean
inductive StateKind where
  | distilled | beer | still | sparklingOtherThanHardCider | sparklingHardCider
  deriving Repr, DecidableEq, ToJson, FromJson
def basicCents (strength : Nat) : StateKind → Nat
  | .beer => 4
  | .still => if strength≤1400 then 1 else 2
  | .sparklingOtherThanHardCider => 30
  | .sparklingHardCider => 2
  | .distilled => if strength≤5000 then 200 else 400
def additionCents (strength : Nat) : StateKind → Nat
  | .beer => 16
  | .still => if strength≤1400 then 19 else 18
  | .sparklingOtherThanHardCider => 0
  | .sparklingHardCider => 18
  | .distilled => if strength≤5000 then 130 else 260
def totalCents (a : Nat) (k : StateKind) := basicCents a k + additionCents a k
theorem quiet_uniform (bp : Nat) : totalCents bp .still=20 := by
 simp only [totalCents,basicCents,additionCents]; split <;> rfl
def drySpirits (ounces abw : Nat) := (if abw≤5000 then 2 else 4)*ounces
structure Sale where
  baseTaxEventAndSeller : Bool
  additionalTaxEventAndSeller : Bool
  specificExemptionConfirmed : Bool
  category : StateKind
  strength : Nat
  gallons : Nat
def ordinaryTax (s : Sale) :=
 if s.baseTaxEventAndSeller && !s.specificExemptionConfirmed then basicCents s.strength s.category*s.gallons else 0
def extraTax (s : Sale) :=
 if s.additionalTaxEventAndSeller && !s.specificExemptionConfirmed then additionCents s.strength s.category*s.gallons else 0
def aggregate (s : Sale) := ordinaryTax s + extraTax s
theorem state_exemption (s : Sale) (h : s.specificExemptionConfirmed) : aggregate s=0 := by
  simp [aggregate,ordinaryTax,extraTax,h]
def isSale (bus23025 selfForRetailOrTransferToAnother customsBrokerToInState licensedImporter : Bool) :=
 bus23025 || selfForRetailOrTransferToAnother || (customsBrokerToInState && !licensedImporter)
def nonbeverage (q : Bool × Bool × Nat × Bool) :=
 let (eligibleNonDrinkSale,packageRule23111or12,milliGallons,exception23113) := q
 eligibleNonDrinkSale && (!packageRule23111or12 || milliGallons>1000 || exception23113)
def name : Article "CA:32001" :=
  ⟨Checkoff.shortName "Alcoholic Beverage Tax Law"⟩
def terms : Article "CA:32002" :=
  ⟨direct (fun requiresOtherContext : Bool => !requiresOtherContext)
    (fun _ => "Definitions in this chapter and Alcoholic Beverage Control Act govern.")⟩
def scopeSale : Article "CA:32003" :=
  ⟨onFacts (fun p : Bool × Bool × Bool × Bool => isSale p.1 p.2.1 p.2.2.1 p.2.2.2)⟩
def definedTax : Article "CA:32004" :=
  ⟨direct (fun chapterNo : Nat => chapterNo != 4 && chapterNo != 5)
    (fun _ => "Part 14 beer, wine or distilled spirits excise.")⟩
def taxpayer : Article "CA:32005" :=
  ⟨onFacts (fun liableUnderThisPart : Bool => liableUnderThisPart)⟩
def proceeding : Article "CA:32007" :=
  ⟨Construction.priorRight.rule⟩
def substituteLocal : Article "CA:32010" :=
  ⟨onFacts (fun part1Or15Or16SalesUse : Bool => !part1Or15Or16SalesUse)⟩
def passingThrough : Article "CA:32051" :=
  ⟨direct (fun q : Bool × Bool × Bool => q.1 && q.2.1)
    (fun (_continuousTransit,_carrierCustody,refusesRequiredCheckOrAffidavit) => ("Exempt while in transit.",refusesRequiredCheckOrAffidavit))⟩
def tradeUse : Article "CA:32052" :=
  ⟨direct nonbeverage (fun _ => "Listed sale exempt. Report covered wine and spirits transactions.")⟩
def taxFreeSale : Article "CA:32053" :=
  ⟨onFacts nonbeverage⟩
def outsideUse : Article "CA:32054" :=
  ⟨direct (fun q : Bool × Bool => q.1 && q.2)
   (fun (_qualifyingLicenseeAndCarrierSale,_entireUseOutside) => "No tax. Qualifying carrier needs no license for specified purchase.")⟩
def brewerState : Article "CA:32151" :=
  ⟨direct (fun s : Sale => s.category != StateKind.distilled) ordinaryTax⟩
def liquidOrDry : Article "CA:32201" :=
  ⟨onFacts (fun p : Sale × Option (Nat × Nat) =>
    let (s,dryOuncesAbw) := p
    if s.category != StateKind.distilled || !s.baseTaxEventAndSeller || s.specificExemptionConfirmed then 0
    else (dryOuncesAbw.map (fun (q,a) => drySpirits q a)).getD (ordinaryTax s))⟩
def carrierSales : Article "CA:32202" :=
  ⟨direct (fun p : Date × Sale => p.2.category==.distilled)
    (fun (inStateCarrierSalesMonth,s) => (ordinaryTax s,months {inStateCarrierSalesMonth with day:=1} 2,"Electronic report and pay."))⟩
def stateSurtax : Article "CA:32220" :=
  ⟨onFacts extraTax⟩
def historicFloor : Article "CA:32221" :=
  ⟨direct (fun p : Bool × Bool × Sale => p.1 && !p.2.1)
    (fun (_unpaidLicensedStockAt1991Cutoff,_exceptedStock,s) =>
       (additionCents s.strength s.category*s.gallons,(⟨1991,8,31⟩ : Date)))⟩
def stateExcise : Article "CA:32222" :=
  ⟨onFacts aggregate⟩
def surtaxRules : Article "CA:32223" :=
  ⟨onFacts (fun p : Nat × Bool => let (chapterNo,contrary) := p; chapterNo != 10 && !contrary)⟩
end TaxLaw.DrinkTaxes
