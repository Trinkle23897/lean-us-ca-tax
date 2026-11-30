import TaxLaw.SingleArticleOutcomes
import TaxLaw.ConversionRules
import TaxLaw.CorporateDividends
import TaxLaw.CorporateMethodChoices
import TaxLaw.DamageAwards
import TaxLaw.DispositionBasis
import TaxLaw.ElectedPeriod
import TaxLaw.Ending
import TaxLaw.GainBasisAndLoss
import TaxLaw.IndividualRules
import TaxLaw.LeasesAndBeneficiaries
import TaxLaw.MethodChanges
import TaxLaw.NatureOfConversion
import TaxLaw.OtherExchanges
import TaxLaw.PaymentChoices
import TaxLaw.RailroadReturns
import TaxLaw.RecordedMethods
import TaxLaw.RetailLease
import TaxLaw.Revivor
import TaxLaw.SelectedStateBasis
import TaxLaw.StateAdditions
import TaxLaw.StatePayment
import TaxLaw.Stewardship
import TaxLaw.Suspension
import TaxLaw.TimberAndRestoration
import TaxLaw.UsefulLife

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive SpecificIncomeTest where
  | byCA_24637 («facts» : TaxLaw.Accounts.Election)
  | byCA_24675 («facts» : TaxLaw.Accounts.Litigation)
  | byCA_24725 («facts» : TaxLaw.Accounts.Control)
  | byUS_482 («facts» : TaxLaw.Accounts.Control)
  | byCA_19004 («proposedDue» : TaxLaw.Date × TaxLaw.Date)
  | byUS_6165 («extension» : Bool × Nat)
  | byUS_6657 («facts» : TaxLaw.Additions.Returned)
  | byCA_23301_5 («facts» : TaxLaw.CompanyLife.CaseFile)
  | byCA_23301_6 («facts» : TaxLaw.CompanyLife.Taxpayer)
  | byCA_23305_2 («facts» : TaxLaw.CompanyLife.Cure)
  | byCA_23305 («facts» : TaxLaw.CompanyLife.Cure)
  | byCA_23305a («facts» : TaxLaw.CompanyLife.Cure)
  | byCA_23362 («facts» : TaxLaw.CompanyLife.Railroad)
  | byCA_23363 («facts» : TaxLaw.CompanyLife.Railroad)
  | byCA_18037 («facts» : TaxLaw.Disposition.Display)
  | byCA_24309 («facts» : TaxLaw.Disposition.LeaseEnding)
  | byCA_24948 («facts» : TaxLaw.Disposition.Reason)
  | byCA_24949_3 («facts» : TaxLaw.Disposition.Substitute)
  | byCA_24949 («facts» : TaxLaw.Disposition.Reason)
  | byCA_24961 («facts» : TaxLaw.Disposition.Affiliation)
  | byCA_24990_7 («startAndSale» : Nat × Nat)
  | byUS_109 («facts» : TaxLaw.Disposition.LeaseEnding)
  | byCA_17278_5 («facts» : TaxLaw.Improvement.Timber)
  | byCA_24351 («facts» : TaxLaw.Machine.Modification)
  | byCA_24354 («facts» : TaxLaw.Machine.Allocation)
  deriving Repr, ToJson, FromJson

inductive SpecificIncomeResult where
  | resultCA_24637 (value : SourceReading.Decision (TaxLaw.Accounts.Conditions))
  | amountOrCount (value : SourceReading.Decision (Nat))
  | resultCA_24725 (value : SourceReading.Decision (Option (Bool × Bool × Bool)))
  | resultUS_482 (value : SourceReading.Decision (Bool × Bool × Bool))
  | test (value : SourceReading.Decision (Bool))
  | resultCA_23301_5 (value : SourceReading.Decision (Bool × List String))
  | resultCA_23305_2 (value : SourceReading.Decision (Bool × String))
  | resultCA_23305 (value : SourceReading.Decision (Bool × Bool))
  | resultCA_23305a (value : SourceReading.Decision (Bool × Bool × String))
  | resultCA_23362 (value : SourceReading.Decision (Bool × Option Int × String))
  | instruction (value : SourceReading.Decision (String))
  | resultCA_18037 (value : SourceReading.Decision (Option Bool))
  | resultCA_17278_5 (value : SourceReading.Decision (Nat × Nat))
  deriving Repr, ToJson, DecidableEq

def specificIncomePlan : SpecificIncomeTest → Plan SpecificIncomeResult
  | .byCA_24637 x =>
    ⟨"24637",[singleArticle Accounts.choiceCA.rule .resultCA_24637
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_24675 x =>
    ⟨"24675",[singleArticle Accounts.patents.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_24725 x =>
    ⟨"24725",[singleArticle Accounts.waterEdge.rule .resultCA_24725
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byUS_482 x =>
    ⟨"US:482",[singleArticle Accounts.reassignment.rule .resultUS_482
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_19004 x =>
    ⟨"19004",[singleArticle Additions.advance.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byUS_6165 x =>
    ⟨"US:6165",[singleArticle Additions.bondLimit.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byUS_6657 x =>
    ⟨"US:6657",[singleArticle Additions.dishonor.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_23301_5 x =>
    ⟨"23301.5",[singleArticle CompanyLife.missingReturn.rule .resultCA_23301_5
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_23301_6 x =>
    ⟨"23301.6",[singleArticle CompanyLife.actualQualification.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_23305_2 x =>
    ⟨"23305.2",[singleArticle CompanyLife.security.rule .resultCA_23305_2
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_23305 x =>
    ⟨"23305",[singleArticle CompanyLife.reinstatement.rule .resultCA_23305
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_23305a x =>
    ⟨"23305a",[singleArticle CompanyLife.name.rule .resultCA_23305a
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_23362 x =>
    ⟨"23362",[singleArticle CompanyLife.railReturn.rule .resultCA_23362
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_23363 x =>
    ⟨"23363",[singleArticle CompanyLife.railRegulations.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_18037 x =>
    ⟨"18037",[singleArticle Disposition.sign.rule .resultCA_18037
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_24309 x =>
    ⟨"24309",[singleArticle Disposition.stateNonRent.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_24948 x =>
    ⟨"24948",[singleArticle Disposition.irrigated.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_24949_3 x =>
    ⟨"24949.3",[singleArticle Disposition.livestockUse.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_24949 x =>
    ⟨"24949",[singleArticle Disposition.livestock.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_24961 x =>
    ⟨"24961",[singleArticle Disposition.affiliation.rule .resultUS_482
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_24990_7 x =>
    ⟨"24990.7",[singleArticle Disposition.foreignSale.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byUS_109 x =>
    ⟨"US:109",[singleArticle Disposition.nonRent.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_17278_5 x =>
    ⟨"17278.5",[singleArticle Improvement.localForest.rule .resultCA_17278_5
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_24351 x =>
    ⟨"24351",[singleArticle Machine.agreed.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_24354 x =>
    ⟨"24354",[singleArticle Machine.trustAllocation.rule .resultCA_17278_5
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def specificIncomeRule := readPlan specificIncomePlan
theorem specificIncome_cases (k : String) (x : SpecificIncomeTest) (v : Judgments SpecificIncomeResult) :
    resolve (specificIncomeRule k) x = some v ↔ permits (specificIncomeRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
