import TaxLaw.StatuteFormats
import TaxLaw.ElectricUse
import TaxLaw.EnergyAccounts
import TaxLaw.ForestProceeds
import TaxLaw.TimberYield

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactUtilitiesInput where
  | readCA_38101 («inScope» : Bool)
  | readCA_38105 («input» : String)
  | readCA_38110 («input» : TaxLaw.Utilities.Quarter)
  | readCA_38115 («input» : TaxLaw.Utilities.Quarter)
  | readCA_38803 («input» : Bool)
  | readCA_40001 («inScope» : Bool)
  | readCA_40003 («inScope» : Bool)
  | readCA_40005 («inScope» : Bool)
  | readCA_40006 («withinExteriorIncludingFederal» : Bool)
  | readCA_40018 («input» : TaxLaw.Utilities.Electric)
  | readCA_40019_1 («input» : TaxLaw.Utilities.Electric)
  | readCA_40019 («input» : TaxLaw.Utilities.Electric)
  | readCA_40022 («collected» : Nat) («principal» : Nat) («tax» : Nat)
  | readCA_40024 («inScope» : Bool)
  | readCA_40035 («utilitySellsForInStateConsumption» : Bool)
  | readCA_40041_5 («input» : TaxLaw.Utilities.Electric)
  | readCA_40041 («input» : TaxLaw.Utilities.Electric)
  | readCA_40043 («input» : TaxLaw.Utilities.Electric)
  | readCA_40044 («input» : TaxLaw.Utilities.Electric)
  | readCA_40181 («inScope» : Bool)
  | readCA_40187 («input» : Bool × Bool × Nat)
  deriving Repr, ToJson, FromJson

inductive EnactUtilitiesValue where
  | instruction (value : SourceReading.Decision (String))
  | test (value : SourceReading.Decision (Bool))
  | outCA_38110 (value : SourceReading.Decision (Except String TaxLaw.Utilities.Yield))
  | outCA_38803 (value : SourceReading.Decision (Option (Nat × Nat × Nat)))
  | outCA_40018 (value : SourceReading.Decision (Except String TaxLaw.Utilities.Current))
  | outCA_40022 (value : SourceReading.Decision (Option (List Nat × Nat)))
  | outCA_40187 (value : SourceReading.Decision (Option (Nat × Nat × List Nat)))
  deriving Repr, ToJson, DecidableEq

def enactUtilitiesPlan : EnactUtilitiesInput → Plan EnactUtilitiesValue
  | .readCA_38101 x =>
    ⟨"38101",[SingleDecisionsLaw.singleArticle Utilities.name_38101.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_38105 x =>
    ⟨"38105",[SingleDecisionsLaw.singleArticle Utilities.rateCounties_38105.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_38110 x =>
    ⟨"38110",[SingleDecisionsLaw.singleArticle Utilities.yield_38110.rule .outCA_38110
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_38115 x =>
    ⟨"38115",[SingleDecisionsLaw.singleArticle Utilities.yield_38115.rule .outCA_38110
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_38803 x =>
    ⟨"38803",[SingleDecisionsLaw.singleArticle Utilities.penalties_38803.rule .outCA_38803
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_40001 x =>
    ⟨"40001",[SingleDecisionsLaw.singleArticle Utilities.title_40001.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_40003 x =>
    ⟨"40003",[SingleDecisionsLaw.singleArticle Utilities.charge_40003.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_40005 x =>
    ⟨"40005",[SingleDecisionsLaw.singleArticle Utilities.authority_40005.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_40006 x =>
    ⟨"40006",[SingleDecisionsLaw.singleArticle Utilities.territory_40006.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_40018 x =>
    ⟨"40018",[SingleDecisionsLaw.singleArticle Utilities.current_40018.rule .outCA_40018
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_40019_1 x =>
    ⟨"40019.1",[SingleDecisionsLaw.singleArticle Utilities.current_40019_1.rule .outCA_40018
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_40019 x =>
    ⟨"40019",[SingleDecisionsLaw.singleArticle Utilities.current_40019.rule .outCA_40018
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_40022 x1 x2 x3 =>
    ⟨"40022",[SingleDecisionsLaw.singleArticle Utilities.payment_40022.rule .outCA_40022
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3))]⟩
  | .readCA_40024 x =>
    ⟨"40024",[SingleDecisionsLaw.singleArticle Utilities.authorization_40024.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_40035 x =>
    ⟨"40035",[SingleDecisionsLaw.singleArticle Utilities.register_40035.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_40041_5 x =>
    ⟨"40041.5",[SingleDecisionsLaw.singleArticle Utilities.current_40041_5.rule .outCA_40018
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_40041 x =>
    ⟨"40041",[SingleDecisionsLaw.singleArticle Utilities.current_40041.rule .outCA_40018
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_40043 x =>
    ⟨"40043",[SingleDecisionsLaw.singleArticle Utilities.current_40043.rule .outCA_40018
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_40044 x =>
    ⟨"40044",[SingleDecisionsLaw.singleArticle Utilities.current_40044.rule .outCA_40018
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_40181 x =>
    ⟨"40181",[SingleDecisionsLaw.singleArticle Utilities.fund_40181.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_40187 x =>
    ⟨"40187",[SingleDecisionsLaw.singleArticle Utilities.felony_40187.rule .outCA_40187
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactUtilitiesRule := readPlan enactUtilitiesPlan
theorem enactUtilities_cases (k : String) (x : EnactUtilitiesInput) (v : Judgments EnactUtilitiesValue) :
    resolve (enactUtilitiesRule k) x = some v ↔ permits (enactUtilitiesRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
