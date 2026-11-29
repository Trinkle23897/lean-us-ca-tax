import TaxLaw.WineStatus
namespace TaxLaw.AlcoholLaw
open SourceReading Procedure Merchants Lean
open DrinkTaxes
structure Brewers where
  permittedTransferIncludingOtherRequirements : Bool
  sameBrewerOrQualifyingCorporateControl : Bool
  independentNoInterestEitherWay : Bool
  receiverAcceptedTax : Bool
  removedAt : Date
  divestedAt : Option Date
def distinctBrewers (b : Brewers) :=
 b.independentNoInterestEitherWay && b.receiverAcceptedTax && b.divestedAt.isSome
def authorizedTransfer (b : Brewers) :=
 b.permittedTransferIncludingOtherRequirements && (b.sameBrewerOrQualifyingCorporateControl || distinctBrewers b)
def endsLiability (b : Brewers) :=
 if authorizedTransfer b && distinctBrewers b then
   b.divestedAt.map (fun d => if d.stamp>b.removedAt.stamp then d else b.removedAt)
 else none
theorem never_early (b : Brewers) (d : Date) (p : endsLiability b=some d) :
 b.removedAt.stamp≤d.stamp := by
 unfold endsLiability at p
 cases h : b.divestedAt <;> simp [h] at p; grind
def beginBrewing : Article "US:5401" :=
  ⟨onFacts (fun q : Bool × Bonds => q.1 && hasCover q.2)⟩
def continuity : Article "US:5402" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
   let (described,unbroken,listedSeparation,abuttingAndAdjacent,authorizedNearbyFacilities) := q
   described && (unbroken || (listedSeparation && abuttingAndAdjacent) || authorizedNearbyFacilities))⟩
def authority5551 : Article "US:5403" :=
  ⟨smallBond.rule⟩
def brewerUse : Article "US:5411" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
   let (authorizedPurpose,approvedNonjeopardizingAlternative,regulationsMet) := q
   regulationsMet && (authorizedPurpose || approvedNonjeopardizingAlternative))⟩
def markRequirement : Article "US:5412" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (forConsumptionOrSale,transfer5414,excepted5222) := q
    forConsumptionOrSale && !transfer5414 && !excepted5222)⟩
def anotherBrewer : Article "US:5413" :=
  ⟨expected "Producer pays tax on prescribed supply in another brewer's marked containers."⟩
def moveBeer : Article "US:5414" :=
  ⟨onFacts (fun b : Brewers => (authorizedTransfer b,endsLiability b))⟩
def brewerRecords : Article "US:5415" :=
  ⟨expected "Preserve prescribed brewer records and make them available to authorized inspection."⟩
def packaging : Article "US:5416" :=
  ⟨onFacts (fun p : Bool × Bool =>
   let (originalConsumerContainer,filled) := p; (originalConsumerContainer,originalConsumerContainer && filled))⟩
def pilot : Article "US:5417" :=
  ⟨grant "Temporary or approved pilot brewery activity does not itself waive bond or payment."⟩
def bulkBeer : Article "US:5418" :=
  ⟨direct (fun p : Bool × Date => p.1) (fun (_authorizedBulkTransfer,released) =>
   ("Shift liability to proprietor of receiving brewery from importer.",released))⟩
end TaxLaw.AlcoholLaw
