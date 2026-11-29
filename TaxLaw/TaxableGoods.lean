import TaxLaw.VehicleUse
namespace TaxLaw.SpecialExcise
open SourceReading Procedure Merchants Lean
def coal : Article "US:4121" :=
  ⟨direct (fun x : Bool × Bool × Bool × Nat => x.1 && !x.2.1)
   (fun (_domesticProducerSale,_lignite,underground,priceCentsPerTon) =>
      min (if underground then 110000 else 55000) (44*priceCentsPerTon))⟩ -- thousandths of cent
structure Doses where
  madeInOrEnteredUS : Bool
  listedHumanPreventiveCategories : Nat
  count : Nat
def taxableDoses (q : Doses) := q.madeInOrEnteredUS && q.listedHumanPreventiveCategories>0
def listedDoses : Article "US:4132" := ⟨onFacts taxableDoses⟩
def perDose : Article "US:4131" :=
  ⟨direct taxableDoses (fun q => 75*q.listedHumanPreventiveCategories*q.count)⟩
inductive Fishing where
  | pole | box | electricMotor | flyLine | line (testPounds : Nat) | otherListed | naturalBait | excluded
def taxableFishing : Fishing → Bool
  | .naturalBait | .excluded => false
  | .line strength => strength≤130
  | _ => true
def priceFishing (x : Fishing) (price : Nat) :=
  match x with
  | .pole => min 1000 (10*price)
  | .electricMotor | .box => 3*price
  | _ => if taxableFishing x then 10*price else 0
def sport : Article "US:4162" := ⟨onFacts taxableFishing⟩
def makerFishing : Article "US:4161" :=
  ⟨onFacts (fun q : Fishing × Nat => priceFishing q.1 q.2)⟩
def leviableCategory : Article "US:4181" :=
  ⟨onFacts (fun q : Bool × Bool × Nat =>
    let (taxableManufacturerSale,statutoryTenPercentClass,priceDollars) := q
    if taxableManufacturerSale then (if statutoryTenPercentClass then 10 else 11)*priceDollars else 0)⟩
def exception4182 : Article "US:4182" :=
  ⟨direct (fun establishedExemptionUnderABC : Bool => establishedExemptionUnderABC)
     (fun _ => "No §4181 tax for covered sale.")⟩
def includedPrice : Article "US:4216" :=
  ⟨onFacts (fun q : Nat × Nat × Nat × Nat =>
    let (price,extraPacking,includedChapterTax,establishedPermittedExclusions) := q
    price+extraPacking-includedChapterTax-establishedPermittedExclusions)⟩
def hired : Article "US:4217" :=
  ⟨direct (fun manufacturerLeaseIncludingRenewal : Bool => manufacturerLeaseIncludingRenewal)
     (fun _ => "Deemed sale.")⟩
def selfUse : Article "US:4218" :=
  ⟨direct (fun q : Bool × Bool × Bool × Bool => q.1 && !q.2.1 && !q.2.2.1 && !q.2.2.2)
    (fun (_makerProducerImporterUse,_4071Tire,_ownTaxableArticleComponent,_otherException) =>
      "Liable as if sold.")⟩
def succeedingSales : Article "US:4219" :=
  ⟨direct (fun q : Bool × Bool => q.1 && q.2)
    (fun (_rightAcquiredByOperationOfLawOrNontaxableTransfer,_sold) => "Seller liable as manufacturer.")⟩
inductive Destination where
  | ownProduction | nextProducer | exportOrResaleForExport | vesselAircraftSupplies
  | government | education | collection | unlisted
  deriving DecidableEq
structure Supply where
  sellerRegisteredOrExcepted : Bool
  firstRegisteredOrExcepted : Bool
  resaleIfAnySecondRegisteredOrExcepted : Bool
  useQualifiedBeforeOtherUse : Bool
  levy : Nat
  partCorD : Bool
  target : Destination
  exported4131MeetsCondition : Bool
  sale : Date
  earlierShipment : Option Date
  qualifyingEvidence : Option Date
def registerAll (x : Supply) :=
  x.sellerRegisteredOrExcepted && x.firstRegisteredOrExcepted && x.resaleIfAnySecondRegisteredOrExcepted
def excludedSale (x : Supply) :=
  let publicUse := x.target==.government || x.target==.education
  let charitable := x.target==.collection
  [4121,4081].contains x.levy || (charitable && x.partCorD) ||
  (x.levy==4064 && (publicUse || charitable)) ||
  (x.levy==4131 && (publicUse || x.target==.vesselAircraftSupplies ||
      (x.target==.exportOrResaleForExport && !x.exported4131MeetsCondition))) ||
  (publicUse && [4051,4071].contains x.levy && x.sale.stamp≥(⟨2028,10,1⟩:Date).stamp)
def documented (x : Supply) :=
  let start := earlier x.sale x.earlierShipment
  registerAll x && x.useQualifiedBeforeOtherUse && x.target != .unlisted && !excludedSale x &&
  (!(x.target==.nextProducer || x.target==.exportOrResaleForExport) ||
    x.qualifyingEvidence.any (fun d => d.stamp≥start.stamp && d.stamp<(months start 6).stamp))
theorem no_assumed_export (x : Supply) (exported : x.target= .exportOrResaleForExport)
    (p : x.qualifyingEvidence=none) : documented x = false := by simp [documented,exported,p]
def useExemption : Article "US:4221" := ⟨onFacts documented⟩
def registerAllParties : Article "US:4222" := ⟨onFacts registerAll⟩
def manufacturer : Article "US:4223" :=
  ⟨direct (fun boughtTaxFreeForFurtherProduction : Bool => boughtTaxFreeForFurtherProduction)
      (fun _ => "Treat purchasing manufacturer or producer as maker.")⟩
def handicraft : Article "US:4225" :=
  ⟨direct (fun nativeHandicraftQualifyingMakerAndLocation : Bool => nativeHandicraftQualifyingMakerAndLocation)
     (fun _ => "Chapter 32 exemption.")⟩
def governmentUse : Article "US:4227" := ⟨Remedy.references ["7871"]⟩
end TaxLaw.SpecialExcise
