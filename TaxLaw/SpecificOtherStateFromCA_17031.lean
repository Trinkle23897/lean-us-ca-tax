import TaxLaw.SingleArticleOutcomes
import TaxLaw.BusinessExpenses
import TaxLaw.ClergyService
import TaxLaw.CouponCode
import TaxLaw.DisallowedRental
import TaxLaw.EmployeeBenefits
import TaxLaw.ExemptCompensation
import TaxLaw.FundPortfolio
import TaxLaw.HealthDeductionsByMonth
import TaxLaw.InCaseOfConflict
import TaxLaw.IsolatedTransfers
import TaxLaw.Leases
import TaxLaw.MeasuredEarnings
import TaxLaw.MortgageEntities
import TaxLaw.OpenAndClosedDefinitions
import TaxLaw.OperatingAsPartners
import TaxLaw.PartContinuity
import TaxLaw.PartMeaning
import TaxLaw.PartYear
import TaxLaw.PartnerProfit
import TaxLaw.PartnerTreatment
import TaxLaw.PublicPayAndAward
import TaxLaw.RestrictedOutlays
import TaxLaw.TiesToEarlierLaw
import TaxLaw.Unincorporated

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive SpecificOtherStateFromCA_17031Test where
  | byCA_17031 («facts» : TaxLaw.Conform.PriorLaw)
  | byCA_17033 («facts» : TaxLaw.Conform.Invalidation)
  | byCA_23032 («facts» : TaxLaw.Conform.Closing)
  | byCA_23034 («facts» : TaxLaw.Conform.Place)
  | byCA_23049_1 («facts» : TaxLaw.Definitions.Trade)
  | byCA_23049_2 («facts» : TaxLaw.Definitions.Trade)
  | byCA_23054 («facts» : TaxLaw.Conform.PriorLaw)
  | byCA_23055 («facts» : TaxLaw.Conform.PriorLaw)
  | byCA_23057 («facts» : TaxLaw.Conform.Invalidation)
  | byCA_17133 («facts» : TaxLaw.Coupon.StateQuestion)
  | byCA_17273 («facts» : TaxLaw.Expense.Coverage)
  | byCA_17299_8 («facts» : TaxLaw.Expense.LateReport)
  | byCA_24447 («facts» : TaxLaw.Expense.LateReport)
  | byCA_17851_5 («facts» : TaxLaw.StateOwner.Business)
  | byCA_17853 («facts» : TaxLaw.FirmPartner.Cost)
  | byCA_17854 («facts» : TaxLaw.FirmPartner.Business)
  | byCA_17131_6 («facts» : TaxLaw.Fringe.Minister)
  | byCA_17146 («facts» : TaxLaw.Fringe.ForeignOfficial)
  | byCA_17154 («facts» : TaxLaw.Fringe.Study)
  | byCA_24870 («facts» : TaxLaw.Funds.Fund)
  | byCA_24874 («facts» : TaxLaw.Funds.Conduit)
  | byCA_6006_3 («facts» : TaxLaw.Leases.Contract)
  | byCA_6023 («facts» : TaxLaw.Leases.TransportEquipment)
  | byCA_6024 («facts» : TaxLaw.Leases.Truck)
  | byCA_6094_1 («facts» : TaxLaw.Leases.Election)
  deriving Repr, ToJson, FromJson

inductive SpecificOtherStateFromCA_17031Result where
  | instruction (value : SourceReading.Decision (String))
  | test (value : SourceReading.Decision (Bool))
  | resultCA_23049_1 (value : SourceReading.Decision (Int × String))
  | resultCA_17133 (value : SourceReading.Decision (TaxLaw.Coupon.StateReply))
  | amountOrCount (value : SourceReading.Decision (Nat))
  | resultCA_17299_8 (value : SourceReading.Decision (String × Nat))
  | resultCA_17851_5 (value : SourceReading.Decision (TaxLaw.StateOwner.Charges))
  | resultCA_6006_3 (value : SourceReading.Decision (TaxLaw.Leases.Form))
  | resultCA_6024 (value : SourceReading.Decision (Bool × Bool))
  deriving Repr, ToJson, DecidableEq

def specificOtherStateFromCA_17031Plan : SpecificOtherStateFromCA_17031Test → Plan SpecificOtherStateFromCA_17031Result
  | .byCA_17031 x =>
    ⟨"17031",[singleArticle Conform.convertPrior.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_17033 x =>
    ⟨"17033",[singleArticle Conform.severable.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_23032 x =>
    ⟨"23032",[singleArticle Conform.shortFY.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_23034 x =>
    ⟨"23034",[singleArticle Conform.companyState.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_23049_1 x =>
    ⟨"23049.1",[singleArticle Conform.ordinaryGain.rule .resultCA_23049_1
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_23049_2 x =>
    ⟨"23049.2",[singleArticle Conform.ordinaryLoss.rule .resultCA_23049_1
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_23054 x =>
    ⟨"23054",[singleArticle Conform.convertCompany1954.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_23055 x =>
    ⟨"23055",[singleArticle Conform.convertCompanyPrior.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_23057 x =>
    ⟨"23057",[singleArticle Conform.severableCompany.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_17133 x =>
    ⟨"17133",[singleArticle Coupon.stateInterest.rule .resultCA_17133
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_17273 x =>
    ⟨"17273",[singleArticle Expense.healthPlan.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_17299_8 x =>
    ⟨"17299.8",[singleArticle Expense.unreported.rule .resultCA_17299_8
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_24447 x =>
    ⟨"24447",[singleArticle Expense.companyReport.rule .resultCA_17299_8
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_17851_5 x =>
    ⟨"17851.5",[singleArticle FirmPartner.fees.rule .resultCA_17851_5
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_17853 x =>
    ⟨"17853",[singleArticle FirmPartner.taxHere.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_17854 x =>
    ⟨"17854",[singleArticle FirmPartner.localGuaranteed.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_17131_6 x =>
    ⟨"17131.6",[singleArticle Fringe.parsonageCA.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_17146 x =>
    ⟨"17146",[singleArticle Fringe.officialCA.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_17154 x =>
    ⟨"17154",[singleArticle Fringe.extraEducation.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_24870 x =>
    ⟨"24870",[singleArticle Funds.CaliforniaM.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_24874 x =>
    ⟨"24874",[singleArticle Funds.remicMinimum.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6006_3 x =>
    ⟨"6006.3",[singleArticle Leases.hire.rule .resultCA_6006_3
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6023 x =>
    ⟨"6023",[singleArticle Leases.transportation.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6024 x =>
    ⟨"6024",[singleArticle Leases.rentalTruck.rule .resultCA_6024
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6094_1 x =>
    ⟨"6094.1",[singleArticle Leases.electPurchaseBasis.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def specificOtherStateFromCA_17031Rule := readPlan specificOtherStateFromCA_17031Plan
theorem specificOtherStateFromCA_17031_cases (k : String) (x : SpecificOtherStateFromCA_17031Test) (v : Judgments SpecificOtherStateFromCA_17031Result) :
    resolve (specificOtherStateFromCA_17031Rule k) x = some v ↔ permits (specificOtherStateFromCA_17031Rule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
