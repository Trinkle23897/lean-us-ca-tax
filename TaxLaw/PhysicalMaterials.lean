import TaxLaw.ShipsInPort
namespace TaxLaw.AssetSitus
open SourceReading Procedure Merchants Lean
inductive Program where
 | control | translator | service | database | application | other
 deriving Repr,ToJson,FromJson,DecidableEq
structure Media where
 kind : Program
 fundamentalNecessary : Bool
 specificUserProblemOnly : Bool
 hardwareMedia : Nat
 programValue : Nat
 deriving Repr,ToJson,FromJson
def basic (m : Media) := m.kind==.control && m.fundamentalNecessary && !m.specificUserProblemOnly
def assessedMedia (m : Media) := m.hardwareMedia + if basic m then m.programValue else 0
theorem compiler_excluded (m : Media) (h : m.kind = .translator) :
 assessedMedia m=m.hardwareMedia := by simp [assessedMedia,basic,h]
def equipment (farm steel registeredLicensed rubber permit craneOrCommercial : Bool)
 (tax prepaidLicenseThisYear : Nat) : Option (Bool × Nat) :=
 if farm then none
 else if steel then some (true,tax)
 else if registeredLicensed && rubber && (!permit || craneOrCommercial) then some (false,0)
 else if rubber && permit then some (true,tax-prepaidLicenseThisYear)
 else none
def bottle (duty assessedHolder depositAfterUse : Bool) (cost dep charge : Nat) :=
 if !duty && assessedHolder && depositAfterUse then some (max (cost-dep) charge) else none
theorem deposit_floor (cost dep charge : Nat) :
 (bottle false true true cost dep charge).getD 0 ≥ charge := by simp [bottle,Nat.le_max_right]
def coHeirs : Article "CA:982" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Nat × Nat =>
    let (undividedEstate,paidByNamedParty,taxes,interest,total) := q
    if undividedEstate && paidByNamedParty && total>0 && interest≤total then some (portion taxes interest total) else none)⟩
def missingHeir : Article "CA:982.1" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (stateDistributionUnlocated,specialLiability) := q
    if stateDistributionUnlocated then some ("estate and State",specialLiability) else none)⟩
def litigated : Article "CA:983" :=
  ⟨onFacts (fun q : Bool × Bool × String =>
    let (inLitigation,statutoryCustodian,office) := q
    if inLitigation && statutoryCustodian then some (office,"court directs payment") else none)⟩
def tollRoad : Article "CA:984" :=
  ⟨onFacts (fun q : Bool × Nat × Nat =>
    let (qualifyingDitchOrRoad,dollarsPerMile,inCountyHundredths) := q
    if qualifyingDitchOrRoad then some (dollarsPerMile*inCountyHundredths) else none)⟩
def bridge : Article "CA:985" :=
  ⟨onFacts (fun q : Bool × Nat × Nat =>
    let (toll,counties,full) := q
    if toll && counties>1 then some (portion full 1 counties) else none)⟩
def artist : Article "CA:986" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Nat =>
    let (artistOwns,everSold,exhibitedForProfit,materialValue) := q
    if artistOwns && !(everSold || exhibitedForProfit) then some materialValue else none)⟩
def localOutside : Article "CA:987" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (outsideLocalOwner,ratios1966And1967,computedByLien) := q
    !outsideLocalOwner || (ratios1966And1967 && computedByLien))⟩
def film : Article "CA:988" :=
  ⟨onFacts (fun q : Bool × Nat × Nat =>
    let (motionPicture,tangible,_rights) := q
    if motionPicture then some tangible else none)⟩
def noPawnbroker : Article "CA:989" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (unredeemedInPossession,ownsToDispose) := q
    unredeemedInPossession && !ownsToDispose)⟩
def migratory : Article "CA:990" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (multicounty,elect,withTimeProration) := q
    multicounty && elect && withTimeProration)⟩
def rolling : Article "CA:994" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool × Bool × Nat × Nat =>
    let (farm,steel,registered,rubber,permit,crane,tax,prepaid) := q
    equipment farm steel registered rubber permit crane tax prepaid)⟩
def programMedia : Article "CA:995" :=
  ⟨onFacts (fun q : Nat × Media =>
    let (year,m) := q
    if year≥1972 then some (assessedMedia m) else none)⟩
def operation : Article "CA:995.2" :=
  ⟨onFacts basic⟩
def returnable : Article "CA:996" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Nat × Nat × Nat =>
    let (dutyBeyondOptionalReturn,softDrinkTypeInPossession,depositAfterInitialUse,cost,depreciation,charge) := q
    bottle dutyBeyondOptionalReturn softDrinkTypeInPossession depositAfterInitialUse cost depreciation charge)⟩
def businessRecords : Article "CA:997" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Nat =>
    let (businessRecords,bookOldNewsMicrofilmOrTaxable995,inventoryOrPurchasedFromInventory,tangible) := q
    if businessRecords && !bookOldNewsMicrofilmOrTaxable995 && !inventoryOrPurchasedFromInventory then some tangible else none)⟩
def timeShare : Article "CA:998" :=
  ⟨onFacts (fun q : Bool × Nat × Nat × Bool =>
    let (taxable,estateValue,_other,ownershipChanges) := q
    if taxable then some (estateValue,ownershipChanges) else none)⟩
end TaxLaw.AssetSitus
