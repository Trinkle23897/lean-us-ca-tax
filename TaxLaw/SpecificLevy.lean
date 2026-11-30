import TaxLaw.SingleArticleOutcomes
import TaxLaw.BurnsTax
import TaxLaw.CarrierPrices
import TaxLaw.FinanceVotes
import TaxLaw.LocalEnergy
import TaxLaw.LodgingTax
import TaxLaw.MandatedCosts
import TaxLaw.QuarterAmendment
import TaxLaw.RetailObjects
import TaxLaw.SupplementExempt
import TaxLaw.SupplementFunds
import TaxLaw.SupplementNotice
import TaxLaw.SupplementScope

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive SpecificLevyTest where
  | byUS_5854 («facts» : TaxLaw.HistoricalLevies.Assessment)
  | byCA_7238 («designatedPurposeBalance» : Bool × Nat)
  | byCA_7282 («facts» : TaxLaw.Levy.Lodging)
  | byCA_7284_2 («unincorporatedAndSource» : Bool × TaxLaw.Levy.Utility)
  | byCA_7284_4 («voteRequiredAndPassed» : Bool × Bool)
  | byCA_7287_9 («practicableOverridden» : Bool × Bool)
  | byCA_7288_5 («distinctSchoolsAndCommunityCollegeDistricts» : Nat × Nat)
  | byCA_2203 («facts» : TaxLaw.LevyAuthority.LocalKind)
  | byCA_2208_5 («facts» : TaxLaw.LevyAuthority.LocalKind)
  | byCA_2208 («facts» : TaxLaw.LevyAuthority.LocalKind)
  | byCA_7202_8 («pledge33641AndBondsOutstanding» : Bool × Bool)
  | byCA_75_13 («facts» : TaxLaw.Supp.Subject)
  | byCA_75_14 («facts» : TaxLaw.Supp.Subject)
  | byCA_75_20 («facts» : TaxLaw.Supp.SupplementalClaim)
  | byCA_75_22 («facts» : TaxLaw.Supp.Claim)
  | byCA_75_32 («receivedAndValid» : Bool × Bool)
  | byCA_75_71 («districtAndCountyBoard» : Bool × Bool)
  | byCA_75_7 («facts» : TaxLaw.Supp.Subject)
  deriving Repr, ToJson, FromJson

inductive SpecificLevyResult where
  | amountOrCount (value : SourceReading.Decision (Nat))
  | resultCA_7238 (value : SourceReading.Decision (Nat × String))
  | test (value : SourceReading.Decision (Bool))
  | resultCA_7287_9 (value : SourceReading.Decision (List Nat))
  | resultCA_7202_8 (value : SourceReading.Decision (String × String))
  | instruction (value : SourceReading.Decision (String))
  deriving Repr, ToJson, DecidableEq

def specificLevyPlan : SpecificLevyTest → Plan SpecificLevyResult
  | .byUS_5854 x =>
    ⟨"US:5854",[singleArticle HistoricalLevies.documentedExemption.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_7238 x =>
    ⟨"7238",[singleArticle Levy.cargoFund.rule .resultCA_7238
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_7282 x =>
    ⟨"7282",[singleArticle Levy.camping.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_7284_2 x =>
    ⟨"7284.2",[singleArticle Levy.countyUtility.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_7284_4 x =>
    ⟨"7284.4",[singleArticle Levy.localPoll.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_7287_9 x =>
    ⟨"7287.9",[singleArticle Levy.markingProcedure.rule .resultCA_7287_9
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_7288_5 x =>
    ⟨"7288.5",[singleArticle Levy.collegeCount.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_2203 x =>
    ⟨"2203",[singleArticle LevyAuthority.cityOnly.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_2208_5 x =>
    ⟨"2208.5",[singleArticle LevyAuthority.districts.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_2208 x =>
    ⟨"2208",[singleArticle LevyAuthority.countyCity.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_7202_8 x =>
    ⟨"7202.8",[singleArticle Local.securityOfBond.rule .resultCA_7202_8
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_75_13 x =>
    ⟨"75.13",[singleArticle Supp.escaped.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_75_14 x =>
    ⟨"75.14",[singleArticle Supp.constitutional.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_75_20 x =>
    ⟨"75.20",[singleArticle Supp.preserve.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_75_22 x =>
    ⟨"75.22",[singleArticle Supp.qualifyTime.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_75_32 x =>
    ⟨"75.32",[singleArticle Supp.survives.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_75_71 x =>
    ⟨"75.71",[singleArticle Supp.independentDistrict.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_75_7 x =>
    ⟨"75.7",[singleArticle Supp.supplementalRoll.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def specificLevyRule := readPlan specificLevyPlan
theorem specificLevy_cases (k : String) (x : SpecificLevyTest) (v : Judgments SpecificLevyResult) :
    resolve (specificLevyRule k) x = some v ↔ permits (specificLevyRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
