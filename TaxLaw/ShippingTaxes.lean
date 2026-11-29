import TaxLaw.CorporateExcise
namespace TaxLaw.SpecialExcise
open SourceReading Procedure Merchants Lean
def portDuty (value : Nat) (qualifyingPortCargo exported exempt : Bool) :=
  if qualifyingPortCargo && !exported && !exempt then value else 0 -- units of 1/800 of a dollar
def harbor : Article "US:4461" :=
  ⟨onFacts (fun q : Nat × Bool × Bool × Bool => portDuty q.1 q.2.1 q.2.2.1 q.2.2.2)⟩
def noExport : Article "US:4462" := ⟨harbor.rule⟩
structure Sea where
  commercial : Bool
  publicVessel : Bool
  usEmbarkOrDisembark : Bool
  berths : Nat
  overnight : Bool
  gamingBeyondWaters : Bool
  betweenDomesticPorts : Bool
  minutes : Nat
  passengersOnceOnly : Nat
def cruise (x : Sea) :=
  let accommodation := decide (x.berths>16)
  x.commercial && !x.publicVessel && x.usEmbarkOrDisembark &&
    ((accommodation && x.overnight) || x.gamingBeyondWaters) &&
    !(accommodation && x.betweenDomesticPorts && x.minutes<720)
def passageBySea : Article "US:4472" := ⟨onFacts cruise⟩
def passengerExcise : Article "US:4471" :=
  ⟨direct cruise (fun x => (3*x.passengersOnceOnly,"Payable by voyage provider."))⟩
def subjectRemittance (made : Date) (coveredPhysicalInput protectedAccountOrCard : Bool) :=
  made.year>2025 && coveredPhysicalInput && !protectedAccountOrCard
def sent : Article "US:4475" :=
  ⟨direct (fun q : Date × Bool × Bool × Nat => subjectRemittance q.1 q.2.1 q.2.2.1)
    (fun (_made,_covered,_exception,dollars) => (dollars,"Cents payable by sender. Provider collects or owes."))⟩
theorem starts_later (d : Date) (h : d.year=2025) (a b : Bool) :
    subjectRemittance d a b=false := by simp [subjectRemittance,h]
structure Petroleum where
  covered2025 : Bool
  establishedPriorTaxSameProduct : Bool
  gallons : Nat
  validSpillCreditCents : Nat
def charge42 (x : Petroleum) :=
  if !x.covered2025 || x.establishedPriorTaxSameProduct then 0 else
    17*x.gallons + (9*x.gallons-42*x.validSpillCreditCents)
def oil : Article "US:4611" := ⟨onFacts charge42⟩
def barrel : Article "US:4612" := ⟨oil.rule⟩
theorem fund_protected (x : Petroleum) (a : x.covered2025) (b : x.establishedPriorTaxSameProduct=false) :
   17*x.gallons ≤ charge42 x ∧ charge42 x≤26*x.gallons := by simp [charge42,a,b]; omega
structure ExciseGoods where
  issuerSaleOrEquivalent : Bool
  listedAndDomesticProductionOrEntry : Bool
  specificExemption : Bool
  tons : Nat
  verifiedCentsPerTon : Nat
def listed4661 (x : ExciseGoods) := x.listedAndDomesticProductionOrEntry && !x.specificExemption
def superfund : Article "US:4661" :=
  ⟨direct (fun q => listed4661 q && q.issuerSaleOrEquivalent) (fun q => q.tons*q.verifiedCentsPerTon)⟩
def definitionDomestic : Article "US:4662" := ⟨onFacts listed4661⟩
structure Entry where
  importedAndSoldOrUsed : Bool
  listedThenAndNotExcepted : Bool
  other4611or4661 : Bool
  establishedTaxCents : Option Nat
  prescribedFallbackCents : Option Nat
  appraisedDollars : Nat
def assessedTax (q : Entry) :=
  if q.importedAndSoldOrUsed && q.listedThenAndNotExcepted && !q.other4611or4661 then
     q.establishedTaxCents.getD (q.prescribedFallbackCents.getD (10*q.appraisedDollars)) else 0
def importDuty : Article "US:4671" := ⟨onFacts assessedTax⟩
def statutoryListing : Article "US:4672" :=
  ⟨onFacts (fun q : Bool × Nat × Nat × Nat × Nat =>
    let (listedAtSaleOrUse,taxableMass,totalMass,taxableValue,totalValue) := q
    (listedAtSaleOrUse,decide (5*taxableMass>totalMass ∨ 5*taxableValue>totalValue)))⟩
theorem once_on_import (q : Entry) (h : q.other4611or4661) : assessedTax q=0 := by
  simp [assessedTax,h]
def ozoneCharge : Article "US:4681" :=
  ⟨direct (fun x : Nat × Nat × Nat × Nat => x.1>1995 && x.2.2.2>0)
   (fun (year,taxablePounds,factorNumerator,factorDenominator) =>
     ((535+45*(year-1995))*taxablePounds*factorNumerator,factorDenominator))⟩
def recycling : Article "US:4682" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (usDiversionOrRecoveryAsPartOfRecycling,originalProduction,otherEnumeratedRecyclingException) := q
    (usDiversionOrRecoveryAsPartOfRecycling && !originalProduction) || otherEnumeratedRecyclingException)⟩
end TaxLaw.SpecialExcise
