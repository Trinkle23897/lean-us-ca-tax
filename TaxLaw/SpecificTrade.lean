import TaxLaw.SingleArticleOutcomes
import TaxLaw.CollectorChoice
import TaxLaw.ConditionalSupportServices
import TaxLaw.DealerPresence
import TaxLaw.Imported
import TaxLaw.IndividualRules
import TaxLaw.Market
import TaxLaw.MerchantInterest
import TaxLaw.MisuseOfRetailCertificates
import TaxLaw.Permits
import TaxLaw.PlatformAct
import TaxLaw.RetailSupply
import TaxLaw.RevenueNotDouble
import TaxLaw.SalesDuties
import TaxLaw.SalesRates
import TaxLaw.SellerQuarterlyFiling
import TaxLaw.SeparateSellerPermits
import TaxLaw.ShopReturns
import TaxLaw.SuccessorSale
import TaxLaw.SupportServices

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive SpecificTradeTest where
  | byCA_6451 («facts» : TaxLaw.Date)
  | byCA_6454 («requiredEftOtherElectronic» : Bool × Bool × Bool)
  | byCA_6457 («facts» : TaxLaw.Merchants.ReportOn)
  | byCA_6594 («leaseUSMissedDuringCV79_end_paid» : Bool × Nat × Nat)
  | byCA_6811 («facts» : TaxLaw.Merchants.Succession)
  | byCA_6813 («allPaidOrSatisfactorilySecured» : Bool × Bool)
  | byCA_6826 («collected» : List Nat)
  | byCA_6831 («atApplicationWrittenAgreement_allAssetsPartnershipName» : Bool × Bool)
  | byCA_6832_6 («art3or6405» : Bool × Bool)
  | byCA_6067 («facts» : TaxLaw.Permits.Application)
  | byCA_6070 («facts» : TaxLaw.Permits.Hearing)
  | byCA_6152 («facts» : TaxLaw.Permits.Organizer)
  | byCA_6154 («facts» : TaxLaw.Permits.Authorization)
  | byCA_6156 («facts» : TaxLaw.Permits.Organizer)
  | byCA_6162 («facts» : TaxLaw.Permits.Organizer)
  | byCA_6172 («facts» : TaxLaw.Permits.Authorization)
  | byCA_6051_6 («facts» : TaxLaw.SalesAct.Flight)
  | byCA_6201_6 («facts» : TaxLaw.SalesAct.Flight)
  | byCA_6206 («facts» : TaxLaw.SalesAct.WhenDue)
  | byCA_6249 («facts» : TaxLaw.SalesAct.Import)
  | byCA_6007_5 («facts» : TaxLaw.Shops.Movement)
  | byCA_6008 («facts» : TaxLaw.Shops.Movement)
  | byCA_6009_1 («facts» : TaxLaw.Shops.Movement)
  | byCA_6041_1 («facts» : TaxLaw.Retail.Marketplace)
  | byCA_6042 («facts» : TaxLaw.Retail.Marketplace)
  deriving Repr, ToJson, FromJson

inductive SpecificTradeResult where
  | resultCA_6451 (value : SourceReading.Decision (TaxLaw.Date))
  | instruction (value : SourceReading.Decision (String))
  | resultCA_6457 (value : SourceReading.Decision (Option Nat × String))
  | amountOrCount (value : SourceReading.Decision (Nat))
  | resultCA_6826 (value : SourceReading.Decision (Nat × String))
  | test (value : SourceReading.Decision (Bool))
  | resultCA_6154 (value : SourceReading.Decision (String × TaxLaw.Date))
  | resultCA_6172 (value : SourceReading.Decision (Option California.Date))
  | resultCA_6249 (value : SourceReading.Decision (String × Bool))
  | resultCA_6009_1 (value : SourceReading.Decision (Bool × Bool))
  | resultCA_6042 (value : SourceReading.Decision (Nat × Bool × String))
  deriving Repr, ToJson, DecidableEq

def specificTradePlan : SpecificTradeTest → Plan SpecificTradeResult
  | .byCA_6451 x =>
    ⟨"6451",[singleArticle Merchants.quarterly.rule .resultCA_6451
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6454 x =>
    ⟨"6454",[singleArticle Merchants.deliverTax.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6457 x =>
    ⟨"6457",[singleArticle Merchants.rental.rule .resultCA_6457
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6594 x =>
    ⟨"6594",[singleArticle Merchants.enjoined.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6811 x =>
    ⟨"6811",[singleArticle Merchants.holdAmount.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6813 x =>
    ⟨"6813",[singleArticle Merchants.issueAfter.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6826 x =>
    ⟨"6826",[singleArticle Merchants.controllerRecords.rule .resultCA_6826
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6831 x =>
    ⟨"6831",[singleArticle Merchants.businessAssets.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6832_6 x =>
    ⟨"6832.6",[singleArticle Merchants.informInstallments.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6067 x =>
    ⟨"6067",[singleArticle Permits.issuance.rule .resultCA_6826
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6070 x =>
    ⟨"6070",[singleArticle Permits.revoke.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6152 x =>
    ⟨"6152",[singleArticle Permits.collectFromProvider.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6154 x =>
    ⟨"6154",[singleArticle Permits.prepayDeadline.rule .resultCA_6154
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6156 x =>
    ⟨"6156",[singleArticle Permits.supportApplication.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6162 x =>
    ⟨"6162",[singleArticle Permits.asRetailer.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6172 x =>
    ⟨"6172",[singleArticle Permits.sunset.rule .resultCA_6172
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6051_6 x =>
    ⟨"6051.6",[singleArticle SalesAct.airSale.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6201_6 x =>
    ⟨"6201.6",[singleArticle SalesAct.airUse.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6206 x =>
    ⟨"6206",[singleArticle SalesAct.separatePrice.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6249 x =>
    ⟨"6249",[singleArticle SalesAct.militaryVehicle.rule .resultCA_6249
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6007_5 x =>
    ⟨"6007.5",[singleArticle Shops.federalContract.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6008 x =>
    ⟨"6008",[singleArticle Shops.keep.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6009_1 x =>
    ⟨"6009.1",[singleArticle Shops.onwardOnly.rule .resultCA_6009_1
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6041_1 x =>
    ⟨"6041.1",[singleArticle Shops.noPart.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6042 x =>
    ⟨"6042",[singleArticle Shops.testFacilitated.rule .resultCA_6042
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def specificTradeRule := readPlan specificTradePlan
theorem specificTrade_cases (k : String) (x : SpecificTradeTest) (v : Judgments SpecificTradeResult) :
    resolve (specificTradeRule k) x = some v ↔ permits (specificTradeRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
