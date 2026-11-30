import TaxLaw.ResaleDiversionAndMisuse

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw RetailTransactionsLaw
open California (Date)
open SalesAct (Residence Asset Presumption)

def outsideDeliveryRows (src : String) (p : OutsideDelivery) : Plan RegionalEffect :=
  let day := p.deliveryDay.valid && p.deliveryDay.stamp ≥ 20260930 && p.purchaser.residentInterestBps ≤ 10000
  let known := day && knownResident true p
  ⟨src,[regionalRow known "Presumed retail purchase for and actual storage or use in California." ++
      seek (!day) "Verify delivery date, amended residency definition and ownership.",
    regionalRow (known && deliveryProof p) "Presumption controverted by retained designated-use statement signed by purchaser or representative, or other satisfactory evidence."]⟩

structure ShellEvidence where
  noSpecificActivityOrPurpose : Bool
  noOutsideLocation : Bool
  noEmployeesWithW2s : Bool
  missingFederalOrRequiredOtherStateReturn : Bool
  deriving Repr, ToJson, FromJson
structure ImportRepairs where
  solelyRepairRetrofitOrModification : Bool
  vesselShopHasPermit : Bool
  localLicenseRequired : Bool
  shopHasLocalLicense : Bool
  faaStationOrManufacturerFacility : Bool
  vehicleExclusivelyWarrantyOrRepair : Bool
  returnedOutside : Option Date
  datedWorkOrderAndTravelStatement : Bool
  deriving Repr, ToJson, FromJson
structure OutsidePurchase where
  asset : Asset
  buyer : Residence
  indicators : ShellEvidence
  bought : Date
  bindingContract : Option Date
  entered : Date
  subjectToCARegistrationInFirstYear : Bool
  subjectToCAPropertyTaxInFirstYear : Bool
  caTimeUsedOrStored : Nat
  fullFirstYearTime : Nat
  commerceUnderRegulations : Bool
  activeDutyBeforeDischarge : Bool
  independentCAIntent : Bool
  repairs : ImportRepairs
  documentedOutsideUseIntent : Bool
  departmentAcceptedRebuttal : Option Bool
  deriving Repr, ToJson, FromJson

/-- Subdivision (d) dates to Stats. 2008, ch. 763. The 2026 change
    concerns residence. Shell indicators do not decide evasive purpose. -/
def preImportAmendment (p : OutsidePurchase) :=
  (p.bought.valid && p.bought.stamp ≤ 20080930) ||
    p.bindingContract.any (fun d => d.valid && d.stamp ≤ 20080930)
def entryFacts (p : OutsidePurchase) : SalesAct.Import :=
  let r := p.repairs
  let shop := match p.asset with
    | .aircraft => r.faaStationOrManufacturerFacility
    | .vessel => r.vesselShopHasPermit && (!r.localLicenseRequired || r.shopHasLocalLicense)
    | .vehicle => false
  let inState := if p.asset == .vehicle then p.subjectToCARegistrationInFirstYear else p.subjectToCAPropertyTaxInFirstYear
  ⟨p.asset,p.buyer,p.bought,p.entered,!preImportAmendment p,inState,
    2*p.caTimeUsedOrStored > p.fullFirstYearTime,p.commerceUnderRegulations,p.activeDutyBeforeDischarge,
    p.independentCAIntent,r.solelyRepairRetrofitOrModification && shop,
    r.vehicleExclusivelyWarrantyOrRepair,r.returnedOutside,r.datedWorkOrderAndTravelStatement,
    p.documentedOutsideUseIntent,p.departmentAcceptedRebuttal⟩
def amendedImport (p : OutsidePurchase) : Option Presumption := do
  let x := entryFacts p
  guard (p.bought.valid && p.entered.valid && p.bought.stamp ≥ 20260930 && p.bought.stamp ≤ p.entered.stamp &&
    p.bindingContract.all (fun d => d.valid && d.stamp ≤ p.bought.stamp) &&
    p.repairs.returnedOutside.all (fun d => d.valid && d.stamp ≥ p.entered.stamp) &&
    p.buyer.residentInterestBps ≤ 10000 && p.caTimeUsedOrStored ≤ p.fullFirstYearTime)
  guard (p.departmentAcceptedRebuttal != some true || SalesAct.warranty x || x.documentedOutsideUseIntent)
  let r := SalesAct.imported x true
  guard (r != .noPresumption || !Procedure.withinMonths p.bought 12 p.entered || p.fullFirstYearTime > 0)
  return r
def articleImportRows (src : String) (p : OutsidePurchase) : Plan RegionalEffect :=
  let x := entryFacts p
  let r := (amendedImport p).getD .inquire
  let row := fun b => regionalRow (r != .inquire && b)
  let resident := SalesAct.deemedResident true p.buyer
  let entity := p.buyer.kind == .closeCorpOrLLC || p.buyer.kind == .partnershipLPOrLLP
  let shell := entity && p.buyer.shellPurposeFound
  let evidence := fun b => row (entity && b) "Evidence relevant to evasive purpose."
  let hints := p.indicators
  ⟨src,[row (r == .presumed || r == .awaitingRebuttal) "Presumed acquired for California consumption and subject to use tax." ++
      row (r == .noPresumption) "Twelve-month presumption unavailable." ++
      row (r == .militaryOwnIntent || r == .militaryWithoutOwnIntent) "Apply §6249 instead." ++
      dueOn (r != .inquire) (Procedure.months p.bought 12) ++ seek (r == .inquire) "Check dates, time period, residence, contract and applicable amendments.",
    row resident "California resident under Vehicle Code §516 or extended rule.",
    row (entity && p.buyer.residentInterestBps ≥ 5000) "At least half of interests held by residents.",
    row (shell && (p.buyer.residentInterestBps > 0 || p.buyer.anyResidentBeneficialOwner)) "Resident owner of shell.",
    row shell "Tax-evasion purpose established. Indicators are nonexclusive.",
    evidence hints.noSpecificActivityOrPurpose,evidence hints.noOutsideLocation,evidence hints.noEmployeesWithW2s,
    evidence hints.missingFederalOrRequiredOtherStateReturn,
    row (p.asset == .vehicle && p.subjectToCARegistrationInFirstYear) "California registration in first year.",
    row (p.asset != .vehicle && p.subjectToCAPropertyTaxInFirstYear) "California property tax in first year.",
    row (!resident && x.caUseOrStorageOverHalfFirstYear) "More than half the first year used or stored in California.",
    row p.documentedOutsideUseIntent "Documentary rebuttal including outside registration admissible." ++
      row (r == .rebutted) "Presumption controverted." ++ seek (r == .awaitingRebuttal) "Await determination on evidence.",
    row (r == .excludedCommerce) "Interstate or foreign commerce exception.",
    regionalRow (preImportAmendment p) "Grandfathered as to amendments by act adding subdivision (d).",
    row (r == .repairExcluded) "Repair-only aircraft or vessel excluded.",
    row (SalesAct.warranty x) "Documented vehicle warranty or repair stay within thirty days including travel."]⟩

def minorityShell : OutsidePurchase :=
  ⟨.vehicle,⟨.partnershipLPOrLLP,false,1,false,true⟩,⟨false,true,true,false⟩,
   ⟨2026,10,1⟩,none,⟨2026,11,1⟩,false,false,30,365,false,false,false,
   ⟨false,false,false,false,false,true,some ⟨2026,11,30⟩,true⟩,false,none⟩
theorem shell_purpose_and_repair_travel :
    amendedImport minorityShell = some .awaitingRebuttal ∧
    amendedImport {minorityShell with buyer := {minorityShell.buyer with shellPurposeFound := false}} = some .noPresumption ∧
    amendedImport {minorityShell with repairs := {minorityShell.repairs with returnedOutside := some ⟨2026,12,1⟩}} =
      some .presumed ∧
    amendedImport {minorityShell with departmentAcceptedRebuttal := some true} = some .rebutted := by decide +kernel
end TaxLaw.StateProcedureLaw
