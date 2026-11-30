import TaxLaw.StatuteFormats
import TaxLaw.CarrierEnforce
import TaxLaw.CarrierLate
import TaxLaw.CarrierPrepay
import TaxLaw.CarrierReceipts
import TaxLaw.CarrierReturns
import TaxLaw.CarrierReview
import TaxLaw.CarrierScope
import TaxLaw.IndividualRules
import TaxLaw.MarineYears

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactInsurersInput where
  | readCA_12004 («input» : TaxLaw.Insurers.Carrier × TaxLaw.Insurers.Voyage)
  | readCA_12006 («inScope» : Bool)
  | readCA_12007 («inScope» : Bool)
  | readCA_12008 («inScope» : Bool)
  | readCA_12103 («input» : TaxLaw.Insurers.Sea)
  | readCA_12107 («input» : Nat × Bool)
  | readCA_12203 («input» : TaxLaw.Insurers.Carrier × Nat × Nat)
  | readCA_12255 («input» : Bool × Int × Nat)
  | readCA_12256 («input» : Nat × Nat × Nat)
  | readCA_12281 («input» : Nat × Bool × Bool)
  | readCA_12287 («input» : TaxLaw.Insurers.Pay)
  | readCA_12289 («input» : Bool × Bool)
  | readCA_12306 («input» : Bool × Int × Nat)
  | readCA_12414 («input» : Nat × Nat × Nat × Nat)
  | readCA_12425 («input» : Nat × Nat)
  | readCA_12426 («input» : Nat × Nat × Nat × Nat)
  | readCA_12430 («input» : Nat × Nat × Bool × Bool)
  | readCA_12432 («input» : Nat × Bool × Option TaxLaw.Date × Bool × Bool)
  | readCA_12492 («levyYear» : Nat)
  | readCA_12633 («input» : Nat × TaxLaw.Insurers.ReviewCase)
  | readCA_12634 («input» : Nat × TaxLaw.Insurers.ReviewCase)
  | readCA_12635 («input» : Nat × TaxLaw.Insurers.ReviewCase)
  | readCA_12637 («input» : TaxLaw.Insurers.Finding × Nat)
  | readCA_12676 («input» : TaxLaw.Date × TaxLaw.Date × Bool × Bool × Bool)
  | readCA_12677 («inScope» : Bool)
  | readCA_12678 («inScope» : Bool)
  | readCA_12680 («inScope» : Bool)
  | readCA_12691 («input» : Bool × Nat)
  deriving Repr, ToJson, FromJson

inductive EnactInsurersValue where
  | test (value : SourceReading.Decision (Bool))
  | outCA_12006 (value : SourceReading.Decision (TaxLaw.Insurers.Office))
  | outCA_12103 (value : SourceReading.Decision (List TaxLaw.Insurers.Port))
  | outCA_12107 (value : SourceReading.Decision (Nat × String))
  | amountOrCount (value : SourceReading.Decision (Nat))
  | outCA_12281 (value : SourceReading.Decision (Option Nat × Option Nat × Nat × TaxLaw.Insurers.Office))
  | outCA_12287 (value : SourceReading.Decision (Nat × Except String TaxLaw.Insurers.PaidLate))
  | instruction (value : SourceReading.Decision (String))
  | outCA_12432 (value : SourceReading.Decision (Option TaxLaw.Date))
  | outCA_12492 (value : SourceReading.Decision (California.Date × Nat × Nat))
  | outCA_12637 (value : SourceReading.Decision (Bool × Bool))
  deriving Repr, ToJson, DecidableEq

def enactInsurersPlan : EnactInsurersInput → Plan EnactInsurersValue
  | .readCA_12004 x =>
    ⟨"12004",[SingleDecisionsLaw.singleArticle Insurers.seaDefinition.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_12006 x =>
    ⟨"12006",[SingleDecisionsLaw.singleArticle Insurers.boardDefinition.rule .outCA_12006
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_12007 x =>
    ⟨"12007",[SingleDecisionsLaw.singleArticle Insurers.commissionerDefinition.rule .outCA_12006
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_12008 x =>
    ⟨"12008",[SingleDecisionsLaw.singleArticle Insurers.controllerDefinition.rule .outCA_12006
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_12103 x =>
    ⟨"12103",[SingleDecisionsLaw.singleArticle Insurers.seaPeriod.rule .outCA_12103
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_12107 x =>
    ⟨"12107",[SingleDecisionsLaw.singleArticle Insurers.marineDates.rule .outCA_12107
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_12203 x =>
    ⟨"12203",[SingleDecisionsLaw.singleArticle Insurers.fundEqualRates.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_12255 x =>
    ⟨"12255",[SingleDecisionsLaw.singleArticle Insurers.quarterlyExtension.rule .outCA_12107
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_12256 x =>
    ⟨"12256",[SingleDecisionsLaw.singleArticle Insurers.paymentsAgainst.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_12281 x =>
    ⟨"12281",[SingleDecisionsLaw.singleArticle Insurers.retaliatoryReturns.rule .outCA_12281
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_12287 x =>
    ⟨"12287",[SingleDecisionsLaw.singleArticle Insurers.retaliationDue.rule .outCA_12287
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_12289 x =>
    ⟨"12289",[SingleDecisionsLaw.singleArticle Insurers.otherRemedies.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_12306 x =>
    ⟨"12306",[SingleDecisionsLaw.singleArticle Insurers.annualExtension.rule .outCA_12107
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_12414 x =>
    ⟨"12414",[SingleDecisionsLaw.singleArticle Insurers.assessOffset.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_12425 x =>
    ⟨"12425",[SingleDecisionsLaw.singleArticle Insurers.multipleYears.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_12426 x =>
    ⟨"12426",[SingleDecisionsLaw.singleArticle Insurers.deficiencyOffset.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_12430 x =>
    ⟨"12430",[SingleDecisionsLaw.singleArticle Insurers.revisionAuthority.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_12432 x =>
    ⟨"12432",[SingleDecisionsLaw.singleArticle Insurers.noticeLimit.rule .outCA_12432
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_12492 x =>
    ⟨"12492",[SingleDecisionsLaw.singleArticle Insurers.lienDate.rule .outCA_12492
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_12633 x =>
    ⟨"12633",[SingleDecisionsLaw.singleArticle Insurers.estimatedPenalty.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_12634 x =>
    ⟨"12634",[SingleDecisionsLaw.singleArticle Insurers.neglectPenalty.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_12635 x =>
    ⟨"12635",[SingleDecisionsLaw.singleArticle Insurers.fraudPenalty.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_12637 x =>
    ⟨"12637",[SingleDecisionsLaw.singleArticle Insurers.interestPower.rule .outCA_12637
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_12676 x =>
    ⟨"12676",[SingleDecisionsLaw.singleArticle Insurers.collectionPeriod.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_12677 x =>
    ⟨"12677",[SingleDecisionsLaw.singleArticle Insurers.ordinaryProcedure.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_12678 x =>
    ⟨"12678",[SingleDecisionsLaw.singleArticle Insurers.attorneyGeneral.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_12680 x =>
    ⟨"12680",[SingleDecisionsLaw.singleArticle Insurers.collectWrit.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_12691 x =>
    ⟨"12691",[SingleDecisionsLaw.singleArticle Insurers.errorRecovery.rule .outCA_12107
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactInsurersRule := readPlan enactInsurersPlan
theorem enactInsurers_cases (k : String) (x : EnactInsurersInput) (v : Judgments EnactInsurersValue) :
    resolve (enactInsurersRule k) x = some v ↔ permits (enactInsurersRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
