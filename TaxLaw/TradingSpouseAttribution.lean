import TaxLaw.SpousesAndDealerLiability
import TaxLaw.FranchiseRightsAdministration
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
open ReturnsAndCollectionLaw (CausedBy allocateFault)

inductive ExciseClaimPeriod where
  | month | quarter | year
  deriving DecidableEq, Repr, ToJson, FromJson
def maritalPeriods : String → List ExciseClaimPeriod
  | "11408.5" | "43159.2" => [.year]
  | "30285" | "46159" | "7657.5" => [.month]
  | "32258" | "41099" | "55045.1" => [.month,.quarter,.year]
  | "43159.1" => [.month,.year]
  | "60210.5" => [.month,.quarter]
  | _ => [.quarter]
inductive SubstantialTradingActivity where
  | sellerTaxableItems | ownsCarOnCARailway
  | distributorTobacco | interstateSellerOrOrdersForCaliforniaTobaccoDelivery
  | beerWineManufactureGrowImportSell | spiritsManufacturerAgencyBrandyRectifyWholesaleSell
  | harvestOwnedTimber | firstTakesTitleFromExemptOwner | unauthorizedHarvest
  | electricUtilitySales | electricityConsumption
  | accessLineSupplier | prepaidMobileSeller | accessLineOrPrepaidUser
  | taxpayerHazardousPart | leadFeePayer105310 | solidWasteDisposalFacility
  | marineTerminal | pipeline | refinery | petroleumTankOwner
  | taxableActivityUnderFeeProcedures
  | taxableDieselSupplier | interstateDieselUser | exemptBus | taxableDieselHighwayOperator
  | taxableMotorFuelSupplier | taxableAircraftFuelDealer | taxableFuelUser | taxableFuelVendor
  deriving DecidableEq, Repr, ToJson, FromJson
def tradingActivities : String → List SubstantialTradingActivity
  | "11408.5" => [.ownsCarOnCARailway]
  | "30285" => [.distributorTobacco,.interstateSellerOrOrdersForCaliforniaTobaccoDelivery]
  | "32258" => [.beerWineManufactureGrowImportSell,.spiritsManufacturerAgencyBrandyRectifyWholesaleSell]
  | "38454.5" => [.harvestOwnedTimber,.firstTakesTitleFromExemptOwner,.unauthorizedHarvest]
  | "40105" => [.electricUtilitySales,.electricityConsumption]
  | "41099" => [.accessLineSupplier,.prepaidMobileSeller,.accessLineOrPrepaidUser]
  | "43159.1" => [.taxpayerHazardousPart]
  | "43159.2" => [.leadFeePayer105310]
  | "45158" => [.solidWasteDisposalFacility]
  | "46159" => [.marineTerminal,.pipeline,.refinery]
  | "50112.6" => [.petroleumTankOwner]
  | "55045.1" => [.taxableActivityUnderFeeProcedures]
  | "60210.5" => [.taxableDieselSupplier,.interstateDieselUser,.exemptBus,.taxableDieselHighwayOperator]
  | "6456" => [.sellerTaxableItems]
  | "7657.5" => [.taxableMotorFuelSupplier,.taxableAircraftFuelDealer]
  | "8880" => [.taxableFuelUser,.taxableFuelVendor]
  | _ => []
inductive MaritalLiabilityBasis where
  | requiredReturn | requiredReport | railLevy | feeBill | other
  deriving DecidableEq, Repr, ToJson, FromJson
inductive MaritalItem where
  | filingOrLevyOmitted | omittedItem | erroneousCreditOrDeduction
  | unpaidReportedOrBilled | otherUnpaidOrDeficiency
  deriving DecidableEq, Repr, ToJson, FromJson
structure TradingLiability where
  applicablePart : Bool
  feeImposedHSC105310 : Bool
  basis : MaritalLiabilityBasis
  discrepancy : MaritalItem
  principalCents : Nat
  relatedInterestCents : Nat
  penaltiesCents : Nat
  otherRelatedCents : Nat
  claimantServices : List SubstantialTradingActivity
  partnerServices : List SubstantialTradingActivity
  useServiceEvidence : Bool
  -- Who caused the entry or, for nonpayment, whose liability was unpaid.
  directAttributionDisregardingCommunity : CausedBy
  deriving Repr, ToJson, FromJson
def totalTradingItem (p : TradingLiability) :=
  p.principalCents+p.relatedInterestCents+p.penaltiesCents+p.otherRelatedCents
def maritalTaxCovers (src : String) (p : TradingLiability) :=
  p.applicablePart && (src != "43159.2" || p.feeImposedHSC105310) &&
    (src != "43159.1" || !p.feeImposedHSC105310)
def specifiedMaritalItem (src : String) (p : TradingLiability) :=
  p.discrepancy != .otherUnpaidOrDeficiency &&
    match p.basis with
    | .requiredReturn => src != "43159.2" && src != "11408.5"
    | .requiredReport => src == "30285"
    | .railLevy => src == "11408.5"
    | .feeBill => (src == "43159.2" || src == "55045.1") && p.discrepancy == .unpaidReportedOrBilled
    | .other => false
def serviceItem (src : String) (p : TradingLiability) :=
  p.discrepancy == .filingOrLevyOmitted || p.discrepancy == .omittedItem ||
    (p.discrepancy == .unpaidReportedOrBilled && ["11408.5","43159.2","55045.1"].contains src)
def attributionOfTradingItem (src : String) (p : TradingLiability) : CausedBy :=
  if !serviceItem src p then p.directAttributionDisregardingCommunity else
  let activities := tradingActivities src
  let claimant := p.claimantServices.any activities.contains
  let partner := p.partnerServices.any activities.contains
  if !claimant && !partner then .undivided
  else if src == "30285" && !p.claimantServices.contains .distributorTobacco &&
      !p.partnerServices.contains .distributorTobacco then .undivided
  else if p.useServiceEvidence then allocateFault (.missingReturnOrOmittedReceipt claimant partner)
  else p.directAttributionDisregardingCommunity
theorem attribution_of_erroneous_entries (src : String) (p : TradingLiability) :
    attributionOfTradingItem src {p with discrepancy := .erroneousCreditOrDeduction} =
      p.directAttributionDisregardingCommunity := by
  simp [attributionOfTradingItem,serviceItem]
end TaxLaw.StateProcedureLaw
