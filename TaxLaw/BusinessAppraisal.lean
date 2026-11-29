import TaxLaw.AssessorTypes
namespace TaxLaw.Parcel
open SourceReading Procedure Merchants Lean
def onLienDate : Article "CA:401.3" := ⟨onFacts (fun generalDate : Date => generalDate)⟩
structure Delinquent where
  yearFromDefaultAndLienTimePassed : Bool
  assessedOtherUnpaid : Option Nat
  publicAcquisitionWithoutTaxDeedSoleReason : Bool
  onRedemptionValuationTaxes : Nat
def alsoDue (d : Delinquent) :=
  if !d.yearFromDefaultAndLienTimePassed then 0
  else d.assessedOtherUnpaid.getD (if d.publicAcquisitionWithoutTaxDeedSoleReason then 0 else d.onRedemptionValuationTaxes)
def pastTax : Article "CA:123" :=
  ⟨onFacts (fun liensAtDeclaration : Nat × List Delinquent =>
    liensAtDeclaration.1+(liensAtDeclaration.2.map alsoDue).sum)⟩
def presentTax : Article "CA:124" :=
  ⟨onFacts (fun lienInDefaultAmount : Bool × Bool => lienInDefaultAmount.1 && !lienInDefaultAmount.2)⟩
def currentRoll : Article "CA:125" :=
  ⟨direct (fun propertyWithCurrentTaxLien : Bool => propertyWithCurrentTaxLien)
    (fun _ => "Containing roll is current")⟩
def stillDefaulted : Article "CA:126" :=
  ⟨onFacts (fun actualLegalDefaultDeclaredUnreleased : Bool × Bool × Bool =>
    actualLegalDefaultDeclaredUnreleased.1 && actualLegalDefaultDeclaredUnreleased.2.1 && actualLegalDefaultDeclaredUnreleased.2.2)⟩
structure Stock where
  ordinarySaleOrLease : Bool
  relatedRawOrUnfinishedOrSpecifiedFarmAnimalsCropsFeed : Bool
  licensedContractorNotYetInRealty : Bool
  actuallyRentedAtLien : Bool
  machineryOrOfficeContents : Bool
  heldForLeaseAndPastOrPlannedUseByLessor : Bool
  mayNotBeLegallySoldOrLeasedInState : Bool
  notReported441 : Bool
  deriving ToJson, Repr, FromJson
def inventory (s : Stock) :=
  (s.ordinarySaleOrLease || s.relatedRawOrUnfinishedOrSpecifiedFarmAnimalsCropsFeed ||
    s.licensedContractorNotYetInRealty) &&
   !s.actuallyRentedAtLien && (!s.machineryOrOfficeContents || s.ordinarySaleOrLease) &&
   !s.heldForLeaseAndPastOrPlannedUseByLessor && !(s.ordinarySaleOrLease && s.mayNotBeLegallySoldOrLeasedInState)
def stocks : Article "CA:129" :=
  ⟨onFacts (fun s : Stock => (inventory s,s.mayNotBeLegallySoldOrLeasedInState && s.notReported441))⟩
def taxFreeStock : Article "CA:219" :=
  ⟨direct (fun s : Nat × Stock => s.1 ≥ 1980 && inventory s.2) (fun _ => "Exempt. Do not assess.")⟩
def trees : Article "CA:223" :=
  ⟨direct (fun personalGrowerListedHeldAndPlantedNursery : Bool × Bool × Bool =>
     personalGrowerListedHeldAndPlantedNursery.1 && personalGrowerListedHeldAndPlantedNursery.2.1 &&
     !personalGrowerListedHeldAndPlantedNursery.2.2) (fun _ => "Exempt")⟩
structure Craft where
  waterTransportCapable : Bool
  aircraft : Bool
  requiredValidFederalDocument : Bool
  documentedUSYacht : Bool
  registeredOrLicensedDMV : Bool
  exemptArticleXIII3l : Bool
def boat (x : Craft) := x.waterTransportCapable && !x.aircraft
def documented (x : Craft) := boat x && !x.exemptArticleXIII3l &&
  ((x.requiredValidFederalDocument && !x.documentedUSYacht) || x.registeredOrLicensedDMV)
def vessel : Article "CA:130" := ⟨onFacts (fun c => (boat c,documented c))⟩
theorem stock_changes (s : Stock) : inventory {s with actuallyRentedAtLien := true} = false := by
  simp [inventory]

inductive Part where
  | acquiredParcel | enterpriseIntangible | listedFinancialInstrument | cash (ordinaryBusiness : Bool)
  | goods (stock : Stock)
  deriving Repr, ToJson, FromJson
def intangibleOrFinancial : Part → Bool
  | .enterpriseIntangible | .listedFinancialInstrument => true
  | .cash b => b
  | _ => false
def exempt212 : Article "CA:212" :=
  ⟨direct intangibleOrFinancial (fun _ => "Exempt. May assume necessary intangibles for productive use.")⟩
def exemptAsset (e : Part) := match e with
  | .goods s => inventory s
  | other => intangibleOrFinancial other
def isParcel : Part → Bool | .acquiredParcel => true | _ => false
structure Portfolio where
  armLengthKnowledgeableNoExigency : Bool
  informationSuppliedIncludingAllocations : Bool
  preponderanceRebutsPrice : Bool
  statutoryPurchaseDollars : Nat
  independentlyAppraisedAmounts : List (Part × Nat)
  multipleParcelsOtherRulesAndIntangiblesSeparated : Bool
  deriving ToJson, Repr, FromJson
def presumed (p : Portfolio) := p.armLengthKnowledgeableNoExigency && p.informationSuppliedIncludingAllocations
def portfolioValue (p : Portfolio) := (p.independentlyAppraisedAmounts.map Prod.snd).sum
def allocated (p : Portfolio) (v : Nat) := p.statutoryPurchaseDollars*v/portfolioValue p
def presumePrice : Article "CA:110" :=
  ⟨direct (fun p => p.multipleParcelsOtherRulesAndIntangiblesSeparated && portfolioValue p > 0)
    (fun p => (presumed p,!p.preponderanceRebutsPrice,
       p.independentlyAppraisedAmounts.map fun (_,v) => (p.statutoryPurchaseDollars*v,portfolioValue p)))⟩
end TaxLaw.Parcel
