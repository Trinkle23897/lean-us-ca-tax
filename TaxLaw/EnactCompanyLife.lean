import TaxLaw.StatuteResult
import TaxLaw.Ending
import TaxLaw.IndividualRules
import TaxLaw.JudgmentOnVoidableContract
import TaxLaw.RailroadReturns
import TaxLaw.Revivor
import TaxLaw.Suspension

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactCompanyLifeInput where
  | readCA_23303 («input» : Bool × Bool)
  | readCA_23304_5 («input» : TaxLaw.CompanyLife.Contract × TaxLaw.CompanyLife.Court)
  | readCA_23305b («input» : Bool × Bool × Bool)
  | readCA_23364 («input» : TaxLaw.CompanyLife.Railroad × TaxLaw.CompanyLife.SubsidiaryClaim)
  | readCA_23364a («input» : TaxLaw.CompanyLife.Railroad × TaxLaw.Date)
  deriving Repr, ToJson, FromJson

inductive EnactCompanyLifeValue where
  | instruction (value : SourceReading.Decision (String))
  | outCA_23304_5 (value : SourceReading.Decision (Bool × Bool))
  | outCA_23305b (value : SourceReading.Decision (String × Bool × String))
  | outCA_23364 (value : SourceReading.Decision (Int × Nat × Nat × Bool))
  deriving Repr, ToJson, DecidableEq

def enactCompanyLifePlan : EnactCompanyLifeInput → Plan EnactCompanyLifeValue
  | .readCA_23303 x =>
    ⟨"23303",[SingleDecisionsLaw.singleArticle CompanyLife.stillTaxed.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_23304_5 x =>
    ⟨"23304.5",[SingleDecisionsLaw.singleArticle CompanyLife.rescission.rule .outCA_23304_5
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_23305b x =>
    ⟨"23305b",[SingleDecisionsLaw.singleArticle CompanyLife.improveRecovery.rule .outCA_23305b
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_23364 x =>
    ⟨"23364",[SingleDecisionsLaw.singleArticle CompanyLife.railUnit.rule .outCA_23364
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_23364a x =>
    ⟨"23364a",[SingleDecisionsLaw.singleArticle CompanyLife.railCommences.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactCompanyLifeRule := readPlan enactCompanyLifePlan
theorem enactCompanyLife_cases (k : String) (x : EnactCompanyLifeInput) (v : Judgments EnactCompanyLifeValue) :
    resolve (enactCompanyLifeRule k) x = some v ↔ permits (enactCompanyLifeRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
