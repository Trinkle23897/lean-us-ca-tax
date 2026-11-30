import TaxLaw.StatuteFormats
import TaxLaw.CumulativeExtraction
import TaxLaw.OilAccounts
import TaxLaw.TankMaintenance

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactResourceFeeInput where
  | readCA_46001 («inScope» : Bool)
  | readCA_46002 («inScope» : Bool)
  | readCA_46003 («input» : Bool)
  | readCA_46006 («governor8670_4» : Bool)
  | readCA_46009 («input» : Bool)
  | readCA_46051 («input» : TaxLaw.ResourceFee.Receipt)
  | readCA_46052 («input» : TaxLaw.ResourceFee.Receipt)
  | readCA_47015 («input» : List (TaxLaw.ResourceFee.Compound × Nat))
  | readCA_47060 («inScope» : Bool)
  | readCA_50101 («inScope» : Bool)
  | readCA_50102 («inScope» : Bool)
  | readCA_50103 («input» : Bool)
  | readCA_50106 («input» : Bool)
  | readCA_50107 («liableHsc25299_41» : Bool)
  | readCA_50152 («inScope» : Bool)
  | readCA_50157 («inScope» : Bool)
  deriving Repr, ToJson, FromJson

inductive EnactResourceFeeValue where
  | instruction (value : SourceReading.Decision (String))
  | test (value : SourceReading.Decision (Bool))
  | outCA_46051 (value : SourceReading.Decision (Except String TaxLaw.ResourceFee.Spill))
  | amountOrCount (value : SourceReading.Decision (Nat))
  deriving Repr, ToJson, DecidableEq

def enactResourceFeePlan : EnactResourceFeeInput → Plan EnactResourceFeeValue
  | .readCA_46001 x =>
    ⟨"46001",[SingleDecisionsLaw.singleArticle ResourceFee.supplement_46001.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_46002 x =>
    ⟨"46002",[SingleDecisionsLaw.singleArticle ResourceFee.incorporation_46002.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_46003 x =>
    ⟨"46003",[SingleDecisionsLaw.singleArticle ResourceFee.construction_46003.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_46006 x =>
    ⟨"46006",[SingleDecisionsLaw.singleArticle ResourceFee.appointment_46006.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_46009 x =>
    ⟨"46009",[SingleDecisionsLaw.singleArticle ResourceFee.agency_46009.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_46051 x =>
    ⟨"46051",[SingleDecisionsLaw.singleArticle ResourceFee.bothFees_46051.rule .outCA_46051
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_46052 x =>
    ⟨"46052",[SingleDecisionsLaw.singleArticle ResourceFee.bothFees_46052.rule .outCA_46051
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_47015 x =>
    ⟨"47015",[SingleDecisionsLaw.singleArticle ResourceFee.convert_47015.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_47060 x =>
    ⟨"47060",[SingleDecisionsLaw.singleArticle ResourceFee.procedure_47060.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_50101 x =>
    ⟨"50101",[SingleDecisionsLaw.singleArticle ResourceFee.name_50101.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_50102 x =>
    ⟨"50102",[SingleDecisionsLaw.singleArticle ResourceFee.chapter_50102.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_50103 x =>
    ⟨"50103",[SingleDecisionsLaw.singleArticle ResourceFee.construction_50103.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_50106 x =>
    ⟨"50106",[SingleDecisionsLaw.singleArticle ResourceFee.department_50106.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_50107 x =>
    ⟨"50107",[SingleDecisionsLaw.singleArticle ResourceFee.payor_50107.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_50152 x =>
    ⟨"50152",[SingleDecisionsLaw.singleArticle ResourceFee.enforcement_50152.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_50157 x =>
    ⟨"50157",[SingleDecisionsLaw.singleArticle ResourceFee.deposit_50157.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactResourceFeeRule := readPlan enactResourceFeePlan
theorem enactResourceFee_cases (k : String) (x : EnactResourceFeeInput) (v : Judgments EnactResourceFeeValue) :
    resolve (enactResourceFeeRule k) x = some v ↔ permits (enactResourceFeeRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
