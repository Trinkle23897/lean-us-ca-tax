import TaxLaw.ProtectedEquipmentContracts
import TaxLaw.ManufacturerReliefAdministration
import TaxLaw.RestoringEquipmentTax

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw SaleExemptionsLaw
open California (Date)
inductive IndustryMeasure where
  | grossRevenue | operatingExpense | wages | productionValue | fullTimeEquivalent
  deriving Repr, ToJson, FromJson, DecidableEq
structure IndustryMix where
  measure : IndustryMeasure
  testedAsEstablishment : Bool
  intendedAndUsedAtThatEstablishment : Bool
  priorFinancialYearOrFirstYearAfterPurchase : Bool
  naics2012AndQuantity : List (Nat × Nat)
  deriving Repr, ToJson, FromJson
def naicsGroup (n : Nat) := if 311100 ≤ n && n ≤ 339999 then n/100 else n
def meetsIndustryMix (predicate : Nat → Bool) (p : IndustryMix) :=
  let basis := if p.testedAsEstablishment then p.intendedAndUsedAtThatEstablishment
    else p.measure == .grossRevenue || p.measure == .operatingExpense
  let total := (p.naics2012AndQuantity.map Prod.snd).sum
  let relevant := p.naics2012AndQuantity.filter (fun a => predicate (naicsGroup a.1))
  basis && p.priorFinancialYearOrFirstYearAfterPurchase && Products.atleastHalf (relevant.map Prod.snd).sum total
inductive ProductiveJob where
  | assembleForDifferentFunction | transformForUltimateRetailOrImproveLifeOrFunction
  | changeCharacteristicsByPhysicalApplication | refineNaturalResource | recycle
  | processThroughRequiredPackaging | storeInputOnProcessSite | storeInputOffsite
  | research174 | maintainRepairMeasureOrTestProcessOrResearch
  | generateNonconventionalPower | gridStorageOrDistributionToConsumers | transmission
  | managementMarketingOrAdministration | other
  deriving DecidableEq, Repr, ToJson, FromJson
def processJob : ProductiveJob → Bool
  | .assembleForDifferentFunction | .transformForUltimateRetailOrImproveLifeOrFunction
  | .changeCharacteristicsByPhysicalApplication | .refineNaturalResource | .recycle
  | .processThroughRequiredPackaging | .storeInputOnProcessSite => true
  | _ => false
def energyJob (k : ProductiveJob) := k == .generateNonconventionalPower || k == .gridStorageOrDistributionToConsumers
def productionMinutes (newer : Bool) (k : ProductiveJob) :=
  processJob k || k == .research174 || k == .maintainRepairMeasureOrTestProcessOrResearch || (newer && energyJob k)
def energyGroup (code : Nat) := Retail.industry code && !pre2018Industry code
structure GroupAcquisition where
  day : Date
  sameBuyerOrContractorForBuyer : Bool
  requiredOrAuthorizedCombinedMemberIncludingContractor : Bool
  claimedQualifiedPurchasesCents : Nat
  deriving Repr, ToJson, FromJson
structure FactoryBuyer where
  tests : List IndustryMix
  taxpayerOrCombinedGroupGross : Multistate.Revenue
  incomeTaxYearBeginning : Nat
  agriculturalTrade25128c1 : Bool
  requiredOrAuthorizedCombined : Bool
  priorAcquisitions : List GroupAcquisition
  deriving Repr, ToJson, FromJson
def includedInGroup (p : FactoryBuyer) (row : GroupAcquisition) :=
  row.sameBuyerOrContractorForBuyer || (p.requiredOrAuthorizedCombined && row.requiredOrAuthorizedCombinedMemberIncludingContractor)
def priorFactoryClaims (b : FactoryBuyer) (d : Date) :=
  let prior := b.priorAcquisitions.filter (fun x => includedInGroup b x && x.day.year == d.year &&
    x.day.stamp ≤ d.stamp && equipmentWindow x.day)
  (prior.map (·.claimedQualifiedPurchasesCents)).sum
def threeFactorTrade (b : FactoryBuyer) :=
  Multistate.method b.taxpayerOrCombinedGroupGross b.incomeTaxYearBeginning == .equalThree
def personBarred (newer : Bool) (b : FactoryBuyer) :=
  threeFactorTrade b && !(newer && b.agriculturalTrade25128c1)
def permittedIndustry (newer : Bool) (b : FactoryBuyer) :=
  b.tests.any (meetsIndustryMix (if newer then Retail.industry else pre2018Industry))
structure FactoryPurchase where
  day : Date
  forBuyer : FactoryBuyer
  asset : Retail.EquipmentKind
  minutesByActivity : List (ProductiveJob × Nat)
  contractorImprovementIntegralOrResearchStorage : Option Bool
  specialBuildingForPower : Bool
  partForMachineControl : Bool
  incomeOrFranchiseLifeAtLeastOneYear : Bool
  deducted17201And17255Or24356 : Bool
  continuingSaleAndPurchaseIfRental : Option Bool
  costOrRental : Nat
  purchaserGavePrescribedCertificate : Bool
  sellerRetainedAndProducedOnRequest : Bool
  purchasedOnWrittenCertificateWithoutTax : Nat
  firstRemovalConversionOrWrongUse : Option Date
  deriving Repr, ToJson, FromJson
def minutesFor (x : FactoryPurchase) (p : ProductiveJob → Bool) :=
  ((x.minutesByActivity.filter (fun entry => p entry.1)).map Prod.snd).sum
def inFactoryYear (x : FactoryPurchase) := x.day.valid && equipmentWindow x.day
def capitalAsset (x : FactoryPurchase) :=
  let long := x.incomeOrFranchiseLifeAtLeastOneYear || x.deducted17201And17255Or24356
  match x.asset with
  | .consumable _ => long
  | .specialIntegralBuilding => !x.specialBuildingForPower || x.day.year ≥ 2018
  | k => Retail.assetQualifies k && (!x.partForMachineControl || long)
def administrationPrimary (x : FactoryPurchase) :=
  Products.atleastHalf (minutesFor x (· == .managementMarketingOrAdministration)) (minutesFor x (fun _ => true))
def primaryProduction (x : FactoryPurchase) :=
  Products.atleastHalf (minutesFor x (productionMinutes (decide (2018 ≤ x.day.year)))) (minutesFor x (fun _ => true))
def coveredConstruction (x : FactoryPurchase) :=
  x.contractorImprovementIntegralOrResearchStorage == some true &&
    minutesFor x (fun k => processJob k || k == .research174 || (2018 ≤ x.day.year && energyJob k)) > 0
def factoryUse (x : FactoryPurchase) :=
  !administrationPrimary x && (if x.contractorImprovementIntegralOrResearchStorage.isSome then coveredConstruction x
      else primaryProduction x)
def factoryPerson (x : FactoryPurchase) :=
  let later := decide (2018 ≤ x.day.year)
  permittedIndustry later x.forBuyer && !personBarred later x.forBuyer
def factoryTerms (x : FactoryPurchase) :=
  inFactoryYear x && factoryPerson x && capitalAsset x && factoryUse x &&
    x.purchaserGavePrescribedCertificate && x.sellerRetainedAndProducedOnRequest &&
    x.continuingSaleAndPurchaseIfRental != some false
def checkedFactory (x : FactoryPurchase) :=
  x.day.valid && x.forBuyer.priorAcquisitions.all (fun a => !(includedInGroup x.forBuyer a) || a.day.valid) &&
    x.firstRemovalConversionOrWrongUse.all (fun d => d.valid && x.day.stamp ≤ d.stamp) &&
    minutesFor x (fun _ => true) > 0 && x.purchasedOnWrittenCertificateWithoutTax ≤ x.costOrRental
def availableForFactory (x : FactoryPurchase) :=
  California.Sales.partialBase x.costOrRental (priorFactoryClaims x.forBuyer x.day)
def adverseInYear (start : Date) (event : Option Date) :=
  event.filter fun d => start.valid && d.valid && d.stamp ≥ start.stamp && d.stamp < start.stamp+10000
def factoryRecovery (p : FactoryPurchase) : Repayment :=
  let claimed := p.purchasedOnWrittenCertificateWithoutTax
  let withinCap := min claimed (availableForFactory p)
  let event := adverseInYear p.day p.firstRemovalConversionOrWrongUse
  let excess := claimed-withinCap
  let back := if event.isSome then withinCap else 0
  ⟨p.day.stamp,excess,event.map (·.stamp),back,withinCap-back,excess+back>0⟩
theorem factory_recovery_conserves_claim (p : FactoryPurchase) :
    (factoryRecovery p).retained + (factoryRecovery p).excessAtPurchase + (factoryRecovery p).recoveredAtEvent =
      p.purchasedOnWrittenCertificateWithoutTax := by
  simp only [factoryRecovery]
  split <;> omega

structure IndustryReview where
  purchase : FactoryPurchase
  historicalRequest : Option Date
  outstandingDeterminationWithInterestAndPenalties : Nat
  paidOnOldDetermination : Nat
  annualAccounts : FiscalInputs
  financeConcurrence : Bool
  deriving Repr, ToJson, FromJson
def reviewOldDeficiency (p : IndustryReview) : OldDeficiency :=
  let x := p.purchase
  ⟨x.day,factoryPerson x && capitalAsset x && factoryUse x &&
      (x.incomeOrFranchiseLifeAtLeastOneYear || x.deducted17201And17255Or24356),
   p.historicalRequest,p.outstandingDeterminationWithInterestAndPenalties,p.paidOnOldDetermination⟩
def powerInstallation : FactoryPurchase :=
  let buyer : FactoryBuyer :=
    ⟨[⟨.grossRevenue,false,false,true,[(221122,50),(722511,50)]⟩],⟨0,0,0,100⟩,2025,false,true,
     [⟨⟨2025,11,1⟩,false,true,19999960000⟩,⟨⟨2024,2,4⟩,true,false,700000⟩]⟩
  ⟨⟨2025,12,1⟩,buyer,.machinery,[(.gridStorageOrDistributionToConsumers,50),(.other,50)],none,false,false,
    true,false,none,90000,true,true,90000,some ⟨2026,11,30⟩⟩
def powerInvestment : IndustryReview :=
  ⟨powerInstallation,none,0,0,⟨2025,70000,1500,90000,10000,none⟩,true⟩
theorem group_power_limit :
    factoryTerms powerInstallation = true ∧
    availableForFactory powerInstallation = 40000 ∧
    (factoryRecovery powerInstallation).recoveredAtEvent = 40000 ∧
    (factoryRecovery powerInstallation).excessAtPurchase = 50000 ∧
    (factoryRecovery {powerInstallation with firstRemovalConversionOrWrongUse := some ⟨2026,12,1⟩}).retained = 40000 ∧
    factoryTerms {powerInstallation with minutesByActivity := [(.transmission,100)]} = false := by decide +kernel
end TaxLaw.StateProcedureLaw
