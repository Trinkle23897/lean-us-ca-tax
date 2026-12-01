import TaxLaw.CheckCorporateRetailFindings
import TaxLaw.ResidentialUnit

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck
open GoodsLaw (Installation)

structure GrossReceipts where
  beforeExclusion : Nat
  feeAndLaborExcluded : Nat
  taxableBalance : Nat
  deriving Repr, ToJson, DecidableEq

def cooperativeTotal (q : Shops.Cooperative) :=
  (GoodsLaw.membership q).map fun n => GrossReceipts.mk q.entire (q.entire - n) n

def CooperativeBalance (q : Shops.Cooperative) (v : GrossReceipts) :=
  q.costEmbedded ≤ q.entire ∧ q.initialOrPeriodicFee + q.monthlyLaborInLieuOrPart ≤ q.entire ∧
  v.beforeExclusion = q.entire ∧ v.taxableBalance + v.feeAndLaborExcluded = v.beforeExclusion ∧
   v.feeAndLaborExcluded = if q.producerOrConsumerMutualLawfulGroup ∧
        q.usedForWelfareOrDistributedProportionately ∧ q.interestBP ≤ 500 then
      min (q.initialOrPeriodicFee+q.monthlyLaborInLieuOrPart) (q.entire - q.costEmbedded)
    else 0

theorem cost_floor_on_cooperative_exclusion (q : Shops.Cooperative) (v : GrossReceipts) :
    cooperativeTotal q = some v ↔ CooperativeBalance q v := by
  rcases v with ⟨b,a,n⟩
  simp [cooperativeTotal,CooperativeBalance,GoodsLaw.fees_preserve_price_floor]
  grind

def cooperativeReceipts := established "Cost, member fees and substitute labor included in receipts"
  cost_floor_on_cooperative_exclusion
  { producerOrConsumerMutualLawfulGroup := true
    usedForWelfareOrDistributedProportionately := true
    interestBP := 500
    costEmbedded := 9000
    entire := 10000
    initialOrPeriodicFee := 800
    monthlyLaborInLieuOrPart := 500 }

def schoolSite := established "Factory, design approval, district site, retailer business site and consumer price"
  GoodsLaw.retailer_school_situs ⟨true,true,true,true,80,true,true,22500000⟩

def factoryDwellings := established "Precut fraction with positive denominator"
  GoodsLaw.housing_and_recovery ⟨true,true,false,false,some (1,2),false,false,14500501,true,true⟩

/-- The initial transaction is used both on a new sale and when
    the same home changes hands later. -/
structure NewHomeSale where
  mobilehomeUnder18008Or18211 : Bool
  newOnRetailSale : Bool
  soldForResidentialInstallation : Bool
  installation : Installation
  thereafterSubjectToPropertyTax : Bool
  deriving Repr, ToJson, FromJson

def ForOccupancy (s : NewHomeSale) (route : Installation) :=
  s.newOnRetailSale ∧ s.mobilehomeUnder18008Or18211 ∧ s.installation = route ∧
  s.soldForResidentialInstallation ∧ s.thereafterSubjectToPropertyTax

def asResidence (s : NewHomeSale) (route : Installation) :=
  s.mobilehomeUnder18008Or18211 && s.newOnRetailSale &&
  s.soldForResidentialInstallation && s.installation == route && s.thereafterSubjectToPropertyTax

theorem residential_installation (s : NewHomeSale) (i : Installation) :
    asResidence s i ↔ ForOccupancy s i := by
  simp [asResidence,ForOccupancy]
  grind

inductive VendorIn where
  | here | outsideEngagedInCalifornia6203 | outsideNotEngaged
  deriving Repr, ToJson, FromJson, DecidableEq

inductive RetailerUse where
  | heldDemonstratedOrDisplayedForSale | installsPermanentFoundation | otherConsumption
  deriving Repr, ToJson, FromJson, DecidableEq

def consumerCertificate (licensed : Bool) (use : RetailerUse) :=
  use == .heldDemonstratedOrDisplayedForSale || (licensed && use == .installsPermanentFoundation)

def PermittedBeforeSale (licensed : Bool) (use : RetailerUse) :=
  use ≠ .otherConsumption ∧ (use = .installsPermanentFoundation → licensed)

theorem preinstallation_requires_license (licensed : Bool) (use : RetailerUse) :
    consumerCertificate licensed use ↔ PermittedBeforeSale licensed use := by
  cases use <;> simp [consumerCertificate,PermittedBeforeSale]

structure HomeAccount where
  initialRetail : NewHomeSale
  nowResoldUsed : Bool
  manufacturerSellsDirectly : Bool
  licensedMobilehomeDealer18002point6 : Bool
  installedByDealer : Bool
  finalRetailSellerIn : VendorIn
  saleOtherwiseSubjectToSalesTax : Bool
  acquisitionCostIncludingIntegralItemsAndOutsideLaborCents : Option Nat
  comparableReadyUnitToCaliforniaRetailerConsumerCents : Option Nat
  retailPriceToCustomerCents : Nat
  writtenCertificateToVendorForResidence : Bool
  laterUseDiffersFromCertifiedPurpose : Bool
  subsequentUseIndependentlyExemptOrExcluded : Bool
  priorUse? : Option RetailerUse := none
  deriving Repr, ToJson, FromJson

/-- Only the location and nexus of the seller to the residential buyer
    matter here. A dealer's upstream supplier can be in another state. -/
def sellerIsConsumer (h : HomeAccount) :=
  h.saleOtherwiseSubjectToSalesTax ||
  (h.licensedMobilehomeDealer18002point6 && h.initialRetail.installation == .foundation18551) ||
  (h.manufacturerSellsDirectly && h.finalRetailSellerIn != .outsideNotEngaged) ||
  h.finalRetailSellerIn == .outsideEngagedInCalifornia6203

def RetailerConsumer (h : HomeAccount) :=
  (h.licensedMobilehomeDealer18002point6 ∧ h.initialRetail.installation = .foundation18551) ∨
  (h.manufacturerSellsDirectly ∧ h.finalRetailSellerIn ≠ .outsideNotEngaged) ∨
  h.saleOtherwiseSubjectToSalesTax ∨ h.finalRetailSellerIn = .outsideEngagedInCalifornia6203

theorem retailer_facts_control (h : HomeAccount) : sellerIsConsumer h ↔ RetailerConsumer h := by
  simp [sellerIsConsumer,RetailerConsumer,or_left_comm,or_assoc]

def nonReportingSeller (h : HomeAccount) := h.finalRetailSellerIn == .outsideNotEngaged && !sellerIsConsumer h
def ResidenceBuyerReports (h : HomeAccount) := ¬RetailerConsumer h ∧ h.finalRetailSellerIn = .outsideNotEngaged

theorem buyer_reports (h : HomeAccount) : nonReportingSeller h ↔ ResidenceBuyerReports h := by
  simp [nonReportingSeller,ResidenceBuyerReports,←retailer_facts_control,and_comm]

/-- Exact units are hundredths of a cent. The presumptive measure
    in Reg. 1610.2(b)(3)(B)5 applies where the buyer must pay use tax
    and evidence of an out-of-state nonmanufacturer's cost is lacking. -/
def homeBase (h : HomeAccount) : Option Nat :=
  if h.manufacturerSellsDirectly then
    h.comparableReadyUnitToCaliforniaRetailerConsumerCents.map (75 * ·)
  else match h.acquisitionCostIncludingIntegralItemsAndOutsideLaborCents with
   | some c => some (75*c)
   | none => if nonReportingSeller h then some (60*h.retailPriceToCustomerCents) else none

def HomeMeasure (h : HomeAccount) (n : Nat) :=
  (h.manufacturerSellsDirectly ∧ ∃ c, h.comparableReadyUnitToCaliforniaRetailerConsumerCents = some c ∧
    4*n = 3*(100*c)) ∨
  (¬h.manufacturerSellsDirectly ∧
    ((∃ c, h.acquisitionCostIncludingIntegralItemsAndOutsideLaborCents = some c ∧ 4*n = 3*(100*c)) ∨
     (h.acquisitionCostIncludingIntegralItemsAndOutsideLaborCents = none ∧
        ResidenceBuyerReports h ∧ 5*n = 3*(100*h.retailPriceToCustomerCents))))

theorem price_source_and_presumption (h : HomeAccount) (n : Nat) :
    homeBase h = some n ↔ HomeMeasure h n := by
  cases a : h.manufacturerSellsDirectly
  · cases b : h.acquisitionCostIncludingIntegralItemsAndOutsideLaborCents <;>
      simp [homeBase,HomeMeasure,←buyer_reports,a,b] <;> grind
  · cases b : h.comparableReadyUnitToCaliforniaRetailerConsumerCents <;>
      simp [homeBase,HomeMeasure,←buyer_reports,a,b] <;> grind

inductive HomeReport where
  | retailSalePeriod
  | installationPeriodAtEarlierPossessionOrEscrow
  | purchaserReturnsUseTax
  deriving Repr, ToJson, DecidableEq

def installsOnSystem (h : HomeAccount) :=
  h.initialRetail.installation == .foundation18551 && h.licensedMobilehomeDealer18002point6 &&
    h.installedByDealer

def homeEvent (h : HomeAccount) : HomeReport :=
  if installsOnSystem h then .installationPeriodAtEarlierPossessionOrEscrow else
  if nonReportingSeller h then .purchaserReturnsUseTax else .retailSalePeriod

def ReportAt (h : HomeAccount) : HomeReport → Prop
  | .purchaserReturnsUseTax => ResidenceBuyerReports h
  | .installationPeriodAtEarlierPossessionOrEscrow =>
       h.installedByDealer ∧
        h.licensedMobilehomeDealer18002point6 ∧ h.initialRetail.installation = .foundation18551
  | .retailSalePeriod =>
       ¬ResidenceBuyerReports h ∧ (¬h.installedByDealer ∨
        ¬h.licensedMobilehomeDealer18002point6 ∨ h.initialRetail.installation ≠ .foundation18551)

theorem event_for_vendor (h : HomeAccount) (v : HomeReport) : homeEvent h = v ↔ ReportAt h v := by
  cases v <;> simp [homeEvent,ReportAt,installsOnSystem,buyer_reports,ResidenceBuyerReports,RetailerConsumer] <;> grind

def deviates (h : HomeAccount) :=
  h.writtenCertificateToVendorForResidence && h.laterUseDiffersFromCertifiedPurpose &&
    !h.subsequentUseIndependentlyExemptOrExcluded

structure HomeObligation where
  measureInHundredthsOfCent : Nat
  changeOfUseDifferenceInHundredthsOfCent : Option Int
  retailerConsumerNoSeparateReimbursement : Bool
  resaleCertificatePermittedForVendorPurchase : Bool
  buyerCertificateAtSaleInFile : Bool
  whenToReport : HomeReport
  deriving Repr, ToJson, DecidableEq

inductive HomeAssessment where
  | outsideThisSection
  | usedExemptOnSaleAndUse
  | residence (report : HomeObligation)
  deriving Repr, ToJson, DecidableEq

def homeObligation (h : HomeAccount) (n : Nat) : HomeObligation :=
  ⟨n,if deviates h then some (100 * (h.retailPriceToCustomerCents : Int) - n) else none,
   sellerIsConsumer h,consumerCertificate h.licensedMobilehomeDealer18002point6
     (h.priorUse?.getD .heldDemonstratedOrDisplayedForSale),h.writtenCertificateToVendorForResidence,homeEvent h⟩

def MatchesCost (h : HomeAccount) (v : HomeObligation) :=
  HomeMeasure h v.measureInHundredthsOfCent ∧
  (if h.writtenCertificateToVendorForResidence ∧ h.laterUseDiffersFromCertifiedPurpose ∧
      ¬h.subsequentUseIndependentlyExemptOrExcluded then
     ∃ d, v.changeOfUseDifferenceInHundredthsOfCent = some d ∧
         d + v.measureInHundredthsOfCent = 100 * (h.retailPriceToCustomerCents : Int)
   else v.changeOfUseDifferenceInHundredthsOfCent = none) ∧
  (v.retailerConsumerNoSeparateReimbursement ↔ RetailerConsumer h) ∧
   (v.resaleCertificatePermittedForVendorPurchase ↔ PermittedBeforeSale h.licensedMobilehomeDealer18002point6
     (h.priorUse?.getD .heldDemonstratedOrDisplayedForSale)) ∧
   v.buyerCertificateAtSaleInFile = h.writtenCertificateToVendorForResidence ∧
   ReportAt h v.whenToReport

theorem purchaser_restores_balance (h : HomeAccount) (v : HomeObligation) :
    (homeBase h).map (homeObligation h) = some v ↔ MatchesCost h v := by
  rcases v with ⟨n,b,c,d,e,k⟩
  simp only [MatchesCost,←retailer_facts_control,←event_for_vendor,←price_source_and_presumption,←preinstallation_requires_license]
  cases homeBase h <;> cases b <;> simp [homeObligation,deviates] <;> grind

def firstRetailOrLater (i : Installation) (h : HomeAccount) : Option HomeAssessment :=
  if !asResidence h.initialRetail i then some .outsideThisSection else
  if sellerIsConsumer h && !h.writtenCertificateToVendorForResidence then none else
  if h.nowResoldUsed then some .usedExemptOnSaleAndUse else
    ((homeBase h).map (homeObligation h)).map HomeAssessment.residence

def FirstSaleControls (i : Installation) (h : HomeAccount) : HomeAssessment → Prop
  | .usedExemptOnSaleAndUse => h.nowResoldUsed ∧ ForOccupancy h.initialRetail i ∧
      (RetailerConsumer h → h.writtenCertificateToVendorForResidence)
  | .outsideThisSection => ¬ForOccupancy h.initialRetail i
  | .residence report => ¬h.nowResoldUsed ∧ ForOccupancy h.initialRetail i ∧
      (RetailerConsumer h → h.writtenCertificateToVendorForResidence) ∧ MatchesCost h report

theorem first_retail_drives_exemption (i : Installation) (h : HomeAccount) (v : HomeAssessment) :
    firstRetailOrLater i h = some v ↔ FirstSaleControls i h v := by
  cases v <;> simp only [FirstSaleControls,firstRetailOrLater,←residential_installation,←retailer_facts_control,
    ←purchaser_restores_balance] <;>
    cases (homeBase h).map (homeObligation h) <;> simp <;> grind

def unitSale (i : Installation) : HomeAccount :=
  ⟨⟨true,true,true,i,true⟩,false,false,true,true,.here,true,some 10000001,none,18000000,true,true,false,none⟩
def homeLaw (i : Installation) := established "核实零售消费者在初次销售时取得的书面居住证明和卖方成本或同类可装住宅价格"
  (first_retail_drives_exemption i) (unitSale i)
def foundationHome := homeLaw .foundation18551
def residentialHome := homeLaw .residence18613

theorem permanent_foundation_installation_controls :
    firstRetailOrLater .foundation18551 (unitSale .foundation18551) =
      some (.residence ⟨750000075,some 1049999925,true,true,true,.installationPeriodAtEarlierPossessionOrEscrow⟩) ∧
    firstRetailOrLater .residence18613 {(unitSale .residence18613) with nowResoldUsed := true} =
      some .usedExemptOnSaleAndUse := by decide +kernel

theorem buyer_and_retailer_are_distinct :
    let localDealer := unitSale .foundation18551
    let remoteSale := { localDealer with
      licensedMobilehomeDealer18002point6 := false
      installedByDealer := false
      saleOtherwiseSubjectToSalesTax := false
      finalRetailSellerIn := .outsideNotEngaged
      acquisitionCostIncludingIntegralItemsAndOutsideLaborCents := none }
    firstRetailOrLater .foundation18551 {localDealer with writtenCertificateToVendorForResidence := false} = none ∧
    sellerIsConsumer {localDealer with finalRetailSellerIn := .outsideNotEngaged} ∧
    homeEvent {localDealer with finalRetailSellerIn := .outsideNotEngaged} = .installationPeriodAtEarlierPossessionOrEscrow ∧
    homeEvent remoteSale = .purchaserReturnsUseTax ∧ homeBase remoteSale = some 1080000000 := by decide +kernel

end TaxLaw.CheckCorporate
