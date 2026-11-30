import TaxLaw.StatuteFormats
import TaxLaw.AnnualGeneration
import TaxLaw.PortAssessment
import TaxLaw.RegulatoryFunds

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactEnvironmentalInput where
  | readCA_43001 («inScope» : Bool)
  | readCA_43003 («input» : Bool)
  | readCA_43005 («input» : Bool × Bool)
  | readCA_43006 («input» : Bool × Bool)
  | readCA_43007 («input» : Bool)
  | readCA_43008_1 («input» : Bool)
  | readCA_43008 («administeredAndCollectedHere» : Bool)
  | readCA_43012 («liableFeeOrTaxAdministeredHere» : Bool)
  | readCA_43013 («input» : Bool)
  | readCA_43053 («input» : TaxLaw.Environmental.Waste)
  | readCA_43502 («input» : Bool × Bool)
  | readCA_43505 («boardHoldsHazardInformation» : Bool)
  | readCA_43551 («input» : Nat × Bool × Nat)
  | readCA_43552 («input» : Nat × Bool × Nat)
  | readCA_43553 («input» : Nat × Bool × Nat)
  | readCA_43554 («input» : Nat × Bool × Nat)
  | readCA_43555 («input» : Nat × Bool × Nat)
  | readCA_43603 («input» : Bool × Bool × Bool × Bool)
  | readCA_43800 («inScope» : Bool)
  | readCA_43802 («inScope» : Bool)
  | readCA_43803 («inScope» : Bool)
  | readCA_43805 («health25117» : Bool)
  | readCA_43808 («inScope» : Bool)
  | readCA_43810 («input» : Bool)
  | readCA_44000 («inScope» : Bool)
  | readCA_44001 («input» : Bool)
  | readCA_44003 («input» : TaxLaw.Environmental.PortCall)
  | readCA_44007 («inScope» : Bool)
  deriving Repr, ToJson, FromJson

inductive EnactEnvironmentalValue where
  | instruction (value : SourceReading.Decision (String))
  | test (value : SourceReading.Decision (Bool))
  | outCA_43005 (value : SourceReading.Decision (Bool × Bool))
  | outCA_43053 (value : SourceReading.Decision (Except String TaxLaw.Environmental.Fees))
  | outCA_43551 (value : SourceReading.Decision (TaxLaw.Environmental.Account × Nat))
  | outCA_43603 (value : SourceReading.Decision (Option (Nat × Nat × Nat × Nat)))
  | outCA_44003 (value : SourceReading.Decision (Except String TaxLaw.Environmental.PortDues))
  deriving Repr, ToJson, DecidableEq

def enactEnvironmentalPlan : EnactEnvironmentalInput → Plan EnactEnvironmentalValue
  | .readCA_43001 x =>
    ⟨"43001",[SingleDecisionsLaw.singleArticle Environmental.name_43001.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_43003 x =>
    ⟨"43003",[SingleDecisionsLaw.singleArticle Environmental.context_43003.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_43005 x =>
    ⟨"43005",[SingleDecisionsLaw.singleArticle Environmental.continued_43005.rule .outCA_43005
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_43006 x =>
    ⟨"43006",[SingleDecisionsLaw.singleArticle Environmental.entity_43006.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_43007 x =>
    ⟨"43007",[SingleDecisionsLaw.singleArticle Environmental.authority_43007.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_43008_1 x =>
    ⟨"43008.1",[SingleDecisionsLaw.singleArticle Environmental.tax_43008_1.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_43008 x =>
    ⟨"43008",[SingleDecisionsLaw.singleArticle Environmental.tax_43008.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_43012 x =>
    ⟨"43012",[SingleDecisionsLaw.singleArticle Environmental.payer_43012.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_43013 x =>
    ⟨"43013",[SingleDecisionsLaw.singleArticle Environmental.payer_43013.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_43053 x =>
    ⟨"43053",[SingleDecisionsLaw.singleArticle Environmental.generator_43053.rule .outCA_43053
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_43502 x =>
    ⟨"43502",[SingleDecisionsLaw.singleArticle Environmental.examine_43502.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_43505 x =>
    ⟨"43505",[SingleDecisionsLaw.singleArticle Environmental.available_43505.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_43551 x =>
    ⟨"43551",[SingleDecisionsLaw.singleArticle Environmental.account_43551.rule .outCA_43551
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_43552 x =>
    ⟨"43552",[SingleDecisionsLaw.singleArticle Environmental.account_43552.rule .outCA_43551
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_43553 x =>
    ⟨"43553",[SingleDecisionsLaw.singleArticle Environmental.account_43553.rule .outCA_43551
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_43554 x =>
    ⟨"43554",[SingleDecisionsLaw.singleArticle Environmental.account_43554.rule .outCA_43551
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_43555 x =>
    ⟨"43555",[SingleDecisionsLaw.singleArticle Environmental.account_43555.rule .outCA_43551
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_43603 x =>
    ⟨"43603",[SingleDecisionsLaw.singleArticle Environmental.records_43603.rule .outCA_43603
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_43800 x =>
    ⟨"43800",[SingleDecisionsLaw.singleArticle Environmental.designation_43800.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_43802 x =>
    ⟨"43802",[SingleDecisionsLaw.singleArticle Environmental.administers_43802.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_43803 x =>
    ⟨"43803",[SingleDecisionsLaw.singleArticle Environmental.director_43803.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_43805 x =>
    ⟨"43805",[SingleDecisionsLaw.singleArticle Environmental.waste_43805.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_43808 x =>
    ⟨"43808",[SingleDecisionsLaw.singleArticle Environmental.treasurer_43808.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_43810 x =>
    ⟨"43810",[SingleDecisionsLaw.singleArticle Environmental.administers_43810.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_44000 x =>
    ⟨"44000",[SingleDecisionsLaw.singleArticle Environmental.title_44000.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_44001 x =>
    ⟨"44001",[SingleDecisionsLaw.singleArticle Environmental.department_44001.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_44003 x =>
    ⟨"44003",[SingleDecisionsLaw.singleArticle Environmental.voyage_44003.rule .outCA_44003
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_44007 x =>
    ⟨"44007",[SingleDecisionsLaw.singleArticle Environmental.fund_44007.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactEnvironmentalRule := readPlan enactEnvironmentalPlan
theorem enactEnvironmental_cases (k : String) (x : EnactEnvironmentalInput) (v : Judgments EnactEnvironmentalValue) :
    resolve (enactEnvironmentalRule k) x = some v ↔ permits (enactEnvironmentalRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
