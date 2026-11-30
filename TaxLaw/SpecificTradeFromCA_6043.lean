import TaxLaw.SingleArticleOutcomes
import TaxLaw.CrossStateExempt
import TaxLaw.ExciseDisclosures
import TaxLaw.HarrisKatz
import TaxLaw.HistoricalAmnesty
import TaxLaw.IndividualRules
import TaxLaw.InterstateSalesAndUses
import TaxLaw.LoanExempt
import TaxLaw.Market
import TaxLaw.OldRemission
import TaxLaw.PlatformAct
import TaxLaw.ReleaseClocks
import TaxLaw.RemissionSurcharge
import TaxLaw.RevenueOffense
import TaxLaw.SalesAdministration
import TaxLaw.SourceReading
import TaxLaw.StoreRecords
import TaxLaw.TransportRevenues

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive SpecificTradeFromCA_6043Test where
  | byCA_6043 («facts» : TaxLaw.Retail.Marketplace)
  | byCA_6046 («facts» : TaxLaw.Retail.Marketplace)
  | byCA_6391 («facts» : TaxLaw.Shops.FixedLease)
  | byCA_6403 («facts» : TaxLaw.Shops.Donate)
  | byCA_6407 («facts» : TaxLaw.Shops.FixedLease)
  | byCA_6408 («facts» : TaxLaw.Shops.Chapter)
  | byCA_6409 («facts» : TaxLaw.Shops.Chapter)
  | byCA_32457 («facts» : TaxLaw.StateTrade.Field)
  | byCA_19731 («facts» : TaxLaw.TraderRights.Program)
  | byCA_19734 («filedRefundDays» : Nat × Nat)
  | byCA_19738 («facts» : TaxLaw.TraderRights.PastDue)
  | byCA_7053 («facts» : TaxLaw.TraderRights.Inspection)
  | byCA_7054 («facts» : TaxLaw.TraderRights.Inspection)
  | byCA_7055 («facts» : TaxLaw.TraderRights.Inspection)
  | byCA_7071 («facts» : TaxLaw.TraderRights.Program)
  | byCA_7075 («facts» : TaxLaw.TraderRights.PastDue)
  | byCA_7076 («feasiblePractical» : Bool)
  | byCA_7089 («elapsedAndStandard» : Nat × Nat)
  | byCA_7098 («revocation6070or6072WithCertainDateDaysAfterMail» : Option Nat)
  | byCA_7101_3 («tax6051_5or6201_5AndRefunds» : Nat × Nat)
  | byCA_7101 («coveredReceipts_notSpecial6452_1» : Nat × Bool)
  | byCA_7104_1 («suspendedXIXB_andNoAllocations» : Bool × Bool)
  | byCA_7153 («violated_otherwiseProvided» : Bool × Bool)
  | byCA_7154 («commission_discovery» : TaxLaw.Date × TaxLaw.Date)
  | byCA_7176 («prior_current_otherRequirements» : TaxLaw.Date × TaxLaw.Date × Bool)
  deriving Repr, ToJson, FromJson

inductive SpecificTradeFromCA_6043Result where
  | test (value : SourceReading.Decision (Bool))
  | instruction (value : SourceReading.Decision (String))
  | amountOrCount (value : SourceReading.Decision (Nat))
  | resultCA_32457 (value : SourceReading.Decision (TaxLaw.StateTrade.Access))
  | resultCA_7055 (value : SourceReading.Decision (Option TaxLaw.Date × String))
  | resultCA_7076 (value : SourceReading.Decision (String × TaxLaw.SourceReading.Decision String))
  | resultCA_7089 (value : SourceReading.Decision (String × Bool))
  | resultCA_7101_3 (value : SourceReading.Decision (Nat × String))
  | resultCA_7153 (value : SourceReading.Decision (String × Nat × Nat × Nat))
  | resultCA_7154 (value : SourceReading.Decision (TaxLaw.Date))
  deriving Repr, ToJson, DecidableEq

def specificTradeFromCA_6043Plan : SpecificTradeFromCA_6043Test → Plan SpecificTradeFromCA_6043Result
  | .byCA_6043 x =>
    ⟨"6043",[singleArticle Shops.salesByPlatform.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6046 x =>
    ⟨"6046",[singleArticle Shops.transferDuty.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6391 x =>
    ⟨"6391",[singleArticle Shops.lessorFixed.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6403 x =>
    ⟨"6403",[singleArticle Shops.localGift.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6407 x =>
    ⟨"6407",[singleArticle Shops.lesseeFixed.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6408 x =>
    ⟨"6408",[singleArticle Shops.medicalLiterature.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6409 x =>
    ⟨"6409",[singleArticle Shops.chapterClasses.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_32457 x =>
    ⟨"32457",[singleArticle StateTrade.records_32457.rule .resultCA_32457
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_19731 x =>
    ⟨"19731",[singleArticle TraderRights.incomeInterval.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_19734 x =>
    ⟨"19734",[singleArticle TraderRights.noAmnestyInterest.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_19738 x =>
    ⟨"19738",[singleArticle TraderRights.initialIncome.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_7053 x =>
    ⟨"7053",[singleArticle TraderRights.preserve.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_7054 x =>
    ⟨"7054",[singleArticle TraderRights.audit.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_7055 x =>
    ⟨"7055",[singleArticle TraderRights.outsideData.rule .resultCA_7055
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_7071 x =>
    ⟨"7071",[singleArticle TraderRights.salesInterval.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_7075 x =>
    ⟨"7075",[singleArticle TraderRights.initialSales.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_7076 x =>
    ⟨"CA:7076@RTC7076.20042266",[singleArticle TraderRights.amnestyForms.rule .resultCA_7076
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_7089 x =>
    ⟨"7089",[singleArticle TraderRights.delayPlan.rule .resultCA_7089
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_7098 x =>
    ⟨"7098",[singleArticle TraderRights.revokeMail.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_7101_3 x =>
    ⟨"7101.3",[singleArticle TraderRights.recoveryFund.rule .resultCA_7101_3
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_7101 x =>
    ⟨"7101",[singleArticle TraderRights.retailFund.rule .resultCA_7101_3
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_7104_1 x =>
    ⟨"7104.1",[singleArticle TraderRights.delayed.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_7153 x =>
    ⟨"7153",[singleArticle TraderRights.misdemeanor.rule .resultCA_7153
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_7154 x =>
    ⟨"7154",[singleArticle TraderRights.penalTime.rule .resultCA_7154
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_7176 x =>
    ⟨"7176",[singleArticle TraderRights.preclusion.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def specificTradeFromCA_6043Rule := readPlan specificTradeFromCA_6043Plan
theorem specificTradeFromCA_6043_cases (k : String) (x : SpecificTradeFromCA_6043Test) (v : Judgments SpecificTradeFromCA_6043Result) :
    resolve (specificTradeFromCA_6043Rule k) x = some v ↔ permits (specificTradeFromCA_6043Rule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
