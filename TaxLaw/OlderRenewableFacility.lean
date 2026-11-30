import TaxLaw.CleanPlantElection

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open California (Date)

inductive RenewableResource where
  | wind | offshoreWind | closed | modifiedClosed
  | animal | forestry | woodWaste | farming
  | geothermal | solar | irrigation | landfillGas | trash
  | hydroExpansion | newHydro
  | waves | rivers | channels | thermalGradient | pipeline
  | refinedCoal | steelFuel | indianCoal | other
  deriving Repr, DecidableEq, ToJson, FromJson

def openBiomass (r : RenewableResource) :=
  [RenewableResource.animal,.forestry,.woodWaste,.farming].contains r
def hydropower (r : RenewableResource) := r == .hydroExpansion || r == .newHydro
def hydrokinetic (r : RenewableResource) :=
  [RenewableResource.waves,.rivers,.channels,.thermalGradient,.pipeline].contains r
def municipal (r : RenewableResource) := r == .landfillGas || r == .trash
def fromCoal (r : RenewableResource) := r == .refinedCoal || r == .steelFuel || r == .indianCoal
def legacyTech : RenewableResource → CleanTechnology
  | .solar => .solar
  | .wind => .wind
  | .offshoreWind => .offshoreWind
  | _ => .other

structure OlderProject where
  election : Production.Elect
  labor : LaborCompliance
  service : Date
  domestic : Bool
  possession : Bool
  netWatts : Nat
  nameplateWatts : Nat
  products : DomesticProducts
  area : EnergyLocation
  funding : TaxExemptFunding
  grantsPlusSubsidiesAndOtherCredits : Nat
  priorOrCurrent : List PreviousPlantCredit
  cashGrant1603 : Bool
  costDatesAndLocationVerified : Bool
  deriving Repr, ToJson, FromJson

def projectTermsKnown (p : OlderProject) :=
  p.costDatesAndLocationVerified && p.service.valid && p.labor.began.valid &&
    p.labor.began.stamp ≤ p.service.stamp && fundingKnown p.funding &&
    p.products.domesticManufacturedCost ≤ p.products.totalManufacturedCost
def projectIncreased (p : OlderProject) :=
  p.netWatts < 1000000 || beforeGuidance p.labor || fullPwa p.labor
def legacyContent (p : OlderProject) (offshore : Bool) :=
  p.service.year > 2022 && domesticMet p.products (domesticThreshold .oldOutput p.labor.began offshore)
def legacyCommunity (p : OlderProject) :=
  p.service.year > 2022 && energyArea p.area .other ⟨2025,1,1⟩
def windDiscount (p : OlderProject) (wind : Bool) :=
  if !wind || p.service.year > 2021 then 0 else
  match p.labor.began.year with
  | 2017 => 20
  | 2018 | 2020 | 2021 => 40
  | 2019 => 60
  | _ => 0
def newBondLaw (p : OlderProject) := decide (p.labor.began.stamp > 20220816)
def preIraSupport (p : OlderProject) :=
  p.funding.proceedsUsed103+p.grantsPlusSubsidiesAndOtherCredits
def financeProduction (p : OlderProject) (cofired : Bool) (n : Nat) :=
  if newBondLaw p then fundedCredit p.funding n else if cofired then n
  else n-min (DRD.ratio 1 2 n) (DRD.ratio (preIraSupport p) p.funding.totalCapitalAdditions n)

/-- Service is the original credit-clock event. For a §45(d) new unit
    or hydro improvement this is the date of that addition. Quantities
    for a new unit exclude pre-existing production. -/
structure ResourceSite where
  source : RenewableResource
  taxpayerOwner : Bool
  producingLesseeOrOperator : Bool := false
  newUnitAt : Option Date := none
  modificationBegan : Option Date := none
  ruralProgramOrApprovedPilot : Bool := false
  marineOrIrrigationStructureDisqualifies : Bool := false
  distributionRatherThanElectricity : Bool := false
  fossilCofireBeyondStartup : Bool := false
  segregatedRecyclablePaper : Bool := false
  fercLicenseAndEnvironmentMet : Bool := false
  damPlaced : Option Date := none
  formerDamWithoutElectricityAtEnactment : Bool := false
  appropriateWaterLevel : Bool := false
  fercExpansionBps : Option Nat := none
  credited25DWind : Bool := false
  credited45K : Bool := false
  gasFromCreditedBiogas : Bool := false
  certifiedFuelOrResourceAndNetIncrement : Bool
  deriving Repr, ToJson, FromJson

def resourceKnown (q : ResourceSite) :=
  q.certifiedFuelOrResourceAndNetIncrement && !q.fercExpansionBps.any (· > 10000) &&
    !q.damPlaced.any (fun d => !d.valid) && !q.newUnitAt.any (fun d => !d.valid) &&
    !q.modificationBegan.any (fun d => !d.valid) &&
    (q.source != .hydroExpansion || q.fercExpansionBps.isSome)
def newUnitValid (p : OlderProject) (q : ResourceSite) : Bool :=
  match q.newUnitAt with
  | none => true
  | some original => original.stamp ≤ p.service.stamp &&
      (if q.source == .trash then original.stamp ≤ 20041022
       else p.service.stamp > 20081003 && (openBiomass q.source || q.source == .closed))
def ownedPlant (q : ResourceSite) := q.taxpayerOwner ||
  ((q.source == .modifiedClosed || openBiomass q.source) && q.producingLesseeOrOperator)
def halfRateFacility (p : OlderProject) (r : RenewableResource) :=
  openBiomass r || municipal r || r == .irrigation ||
    (p.service.year ≤ 2022 && (hydropower r || hydrokinetic r))
def legacyYears (p : OlderProject) (r : RenewableResource) :=
  if p.service.stamp ≤ 20050808 && (openBiomass r || municipal r || r == .irrigation ||
    r == .solar || r == .geothermal) then 5 else 10
def legacyClock (p : OlderProject) (r : RenewableResource) : Date :=
  if r == .modifiedClosed && p.service.stamp < 20041022 then ⟨2004,10,22⟩
  else if openBiomass r && r != .animal && p.service.stamp < 20041022 then ⟨2005,1,1⟩
  else p.service

def renewableFacility (p : OlderProject) (q : ResourceSite) : Bool :=
  let start := p.service.stamp
  let w := p.nameplateWatts
  match q.source with
  | .wind | .offshoreWind => start > 19931231 && !q.credited25DWind
  | .closed => decide (start > 19921231)
  | .modifiedClosed => start < 20250101 && q.ruralProgramOrApprovedPilot &&
      q.modificationBegan.any (fun d => d.stamp ≥ start && d.year < 2025)
  | .animal => !q.fossilCofireBeyondStartup && start > 20041022 && w ≥ 150000
  | .forestry | .woodWaste | .farming => !q.fossilCofireBeyondStartup
  | .geothermal => decide (start > 20041022)
  | .solar => decide (start ≥ 20220101)
  | .irrigation => start > 20041022 && start < 20081003 &&
       150000 ≤ w && w < 5000000 && !q.marineOrIrrigationStructureDisqualifies
  | .landfillGas => start > 20041022 && !q.credited45K && !q.segregatedRecyclablePaper
  | .trash => start > 20041022 && !q.segregatedRecyclablePaper
  | .hydroExpansion => start > 20050808 && q.damPlaced.any (·.stamp ≤ 20050808) &&
       q.fercExpansionBps.isSome
  | .newHydro => start > 20050808 && q.damPlaced.any (·.stamp < 20050808) &&
       q.fercLicenseAndEnvironmentMet && q.formerDamWithoutElectricityAtEnactment && q.appropriateWaterLevel
  | .waves | .rivers | .channels | .thermalGradient | .pipeline =>
       start ≥ 20081003 && w ≥ (if p.service.year > 2022 then 25000 else 150000) &&
       !q.marineOrIrrigationStructureDisqualifies &&
       (q.source != .pipeline || (p.service.year > 2022 && q.distributionRatherThanElectricity))
  | _ => false

def earlierSite (p : OlderProject) (q : ResourceSite) :=
  projectTermsKnown p && resourceKnown q && ownedPlant q && (p.domestic || p.possession) &&
    p.labor.began.year < 2025 && p.netWatts > 0 && !q.gasFromCreditedBiogas &&
    newUnitValid p q && renewableFacility p q

def olderSolar (elect : Production.Elect) : OlderProject :=
  let v := cleanFacility elect 15
  let labor := {(recordedWork 180) with began := ⟨2024,12,28⟩}
  ⟨elect,labor,v.service,true,false,v.netWatts,1040000,{v.products with directPay6417 := false},
   v.area,⟨25000,100000⟩,0,[],false,true⟩
def resourceOwner (r : RenewableResource) : ResourceSite :=
  {source := r, taxpayerOwner := true, certifiedFuelOrResourceAndNetIncrement := true}

end TaxLaw.BusinessCreditsLaw
